"""Check the structure of a generated site: both editions, exercises, navigation and release files.

Usage: python3 check_site.py SITE_DIR

The checks read only the generated files, the practice file list and the chapter
count, so they also apply to a site built from another commit.
"""
import hashlib
from html import unescape
from html.parser import HTMLParser
import io
import json
from pathlib import Path
import posixpath
import re
import sys
from urllib.parse import unquote, urlsplit
import zipfile

from lean_playground import CODESPACES_URL, lean_module_paths, playground_config
from book_lean import CHAPTERS
from korean_site import check_zero
from polish import check_redundant_lean_labels
import published_anchors

ROOT = Path(__file__).resolve().parent
BOOK_DIR = ROOT / 'ToyJaxBook'
PRACTICE_LIST = ROOT.parent / 'tools' / 'practice-files.txt'
BOOK_JSON = ROOT.parent / '.github' / 'book.json'
# The unnumbered preface comes before the first chapter in the reading order.
PREFACE = 'preface/index.html'
# A hint is folded under its exercise, or written as one open line that starts with "Hint:".
OPEN_HINT = re.compile(r'<p\b[^>]*>\s*(?:<[^>]+>\s*)*(?:Hint|힌트)\s*[:.]')
STATIC = (
    'reader.css', 'reader.js', 'feedback.css', 'feedback.js', 'discussion.js', 'korean-search.js',
    'textbook-ui.css', 'lean-playground.css', 'lean-playground.js',
    'workbook-drafts.mjs', 'workbook-views.mjs', 'workbook-views.css', 'workbook.html',
)
# The workbook view of an exercise (verso/workbooks.py), and the editors it may open.
WORKBOOK_VIEW = re.compile(r'<div class="workbook" data-workbook-exercise="([^"]+)" data-workbook-descriptor="([^"]+)"></div>')
WORKBOOK_EDITOR = 'https://plbook-lean.duckdns.org/'
WORKBOOK_KEYS = {'book', 'edition', 'chapter', 'exercise', 'revision', 'starter', 'fallbackStarter',
                 'editor', 'project', 'fallbackProject'}
EXPECTED_PROJECT = 'ToyJaxBook'
EXPECTED_RAW_PREFIX = '/Maokami/lean4-compiler-verification/main/verso/ToyJaxBook/'
EXPECTED_LEAN_CARDS = {
    # Chapters 1 to 5 show every proof in the text and have no folded card (one fold per chapter
    # at most).
    6: (('Ch06', 'run_append'),),
    7: (('Ch07', 'optimized_after'),),
}
PROOF_HREF_RE = re.compile(r'^lean/([A-Za-z0-9_.-]+)\.html#([^#]+)$')
DECL_SPAN_ID_RE = re.compile(r'<span id="([^"]+)">')
# Generated Verso directories that this check does not crawl for links.
SKIPPED = ('-verso-', 'find/', 'search/')


class Page(HTMLParser):
    def __init__(self, text):
        super().__init__(convert_charrefs=True)
        self.ids = []
        self.passages = []
        self.links = []
        self.scripts = []
        self.styles = []
        self.base = ''
        self.details = []
        self.feedback = []
        self.feed(text)
        self.close()

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if 'id' in a:
            self.ids.append(a['id'])
        if 'data-passage' in a:
            self.passages.append(a['id'])
        if tag == 'base':
            self.base = a.get('href', '')
        if tag == 'a' and a.get('href') is not None:
            self.links.append(a['href'])
        if tag == 'script' and a.get('src'):
            self.scripts.append(a['src'])
        if tag == 'link' and a.get('rel') == 'stylesheet':
            self.styles.append(a.get('href', ''))
        if tag == 'details':
            self.details.append(a)
        if tag == 'aside' and 'reader-feedback' in a.get('class', ''):
            self.feedback.append(a)


class LeanCardParser(HTMLParser):
    """Extract every <details class="reading-detail"> card, its attributes, summary text and links."""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.cards = []
        self._stack = []

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == 'details':
            classes = set((a.get('class') or '').split())
            card = None
            if 'reading-detail' in classes:
                card = {
                    'attrs': a,
                    'classes': classes,
                    'summary': [],
                    'in_summary': False,
                    'links': [],
                    'has_card_actions': False,
                }
                self.cards.append(card)
            self._stack.append(card)
            return
        active = self._stack[-1] if self._stack else None
        if active is None:
            return
        if tag == 'summary':
            active['in_summary'] = True
        elif tag == 'div' and 'lean-card-actions' in (a.get('class') or '').split():
            active['has_card_actions'] = True
        elif tag == 'a' and 'href' in a:
            active['links'].append((a['href'] or '', set((a.get('class') or '').split())))

    def handle_endtag(self, tag):
        if tag == 'summary' and self._stack and self._stack[-1] is not None:
            self._stack[-1]['in_summary'] = False
        elif tag == 'details' and self._stack:
            self._stack.pop()

    def handle_data(self, data):
        if self._stack and self._stack[-1] is not None and self._stack[-1]['in_summary']:
            self._stack[-1]['summary'].append(data)


def parse_playground_fragment(href, expected_base):
    """Independently decode a lean4web URL per parseArgs (raw keys, percent-decoded values)."""
    parts = urlsplit(href)
    origin_path = f'{parts.scheme}://{parts.netloc}{parts.path}'.rstrip('/')
    assert origin_path == expected_base.rstrip('/'), (href, expected_base)
    assert not parts.query, (href, 'unexpected query string')
    assert parts.fragment, (href, 'missing fragment')
    params = {}
    for item in parts.fragment.split('&'):
        assert '=' in item, (href, item)
        key, value = item.split('=', 1)
        assert key not in params, (href, 'duplicate fragment parameter', key)
        params[key] = unquote(value)
    return params


def assert_playground_module_url(href, expected_base, expected_project, relpath):
    """Verify a decoded Playground URL selects expected_project and raw GitHub path for relpath."""
    params = parse_playground_fragment(href, expected_base)
    assert params.get('project') == expected_project, (href, params, expected_project)
    assert 'url' in params and 'code' not in params, (href, params)
    raw = urlsplit(params['url'])
    assert raw.scheme == 'https' and raw.netloc == 'raw.githubusercontent.com', (href, raw)
    assert raw.path == EXPECTED_RAW_PREFIX + relpath, (href, raw.path, relpath)
    assert (BOOK_DIR / relpath).is_file(), (relpath, 'missing source file under verso/ToyJaxBook')


def check_lean_formalization_cards(n, page_text, ko, site):
    """Verify chapter data-detail-kind='lean' cards: collapsed, single valid proof anchor, and Playground URL."""
    site = Path(site)
    base_url, project = playground_config()
    assert project == EXPECTED_PROJECT, (project, EXPECTED_PROJECT)
    known = lean_module_paths()

    parser = LeanCardParser()
    parser.feed(page_text)
    parser.close()
    for card in parser.cards:
        summary_text = ''.join(card['summary']).strip()
        if re.match(r'^Lean 4 (?:formalization|형식화)\b', summary_text):
            assert card['attrs'].get('data-detail-kind') == 'lean', (n, ko, summary_text, 'unclassified Lean card')

    lean_cards = [c for c in parser.cards if c['attrs'].get('data-detail-kind') == 'lean']
    expected = EXPECTED_LEAN_CARDS.get(n, ())
    assert len(lean_cards) == len(expected), (n, ko, f'expected {len(expected)} Lean card(s), found {len(lean_cards)}')

    for card, (expected_mod, expected_decl) in zip(lean_cards, expected):
        assert 'open' not in card['attrs'], (n, ko, expected_mod, 'Lean card must be collapsed by default')
        proof_links = [href for href, _ in card['links'] if PROOF_HREF_RE.fullmatch(href)]
        assert len(proof_links) == 1, (n, ko, expected_mod, 'expected exactly 1 proof link', proof_links)
        match = PROOF_HREF_RE.fullmatch(proof_links[0])
        mod_name, decl_name = match.group(1), match.group(2)
        assert (mod_name, decl_name) == (expected_mod, expected_decl), (
            n, ko, (mod_name, decl_name), (expected_mod, expected_decl)
        )

        mod_html_path = site / 'lean' / f'{mod_name}.html'
        assert mod_html_path.is_file(), (n, ko, mod_html_path)
        mod_html = mod_html_path.read_text(encoding='utf-8')
        decl_ids = DECL_SPAN_ID_RE.findall(mod_html)
        assert decl_ids.count(decl_name) == 1, (n, ko, mod_name, decl_name, 'missing or duplicate declaration id')

        pg_links = [
            href for href, classes in card['links']
            if 'lean-playground-btn' in classes or '#project=' in href or (base_url and href.startswith(base_url))
        ]
        if base_url:
            assert card['has_card_actions'], (n, ko, expected_mod, 'missing .lean-card-actions')
            assert len(pg_links) == 1, (n, ko, expected_mod, 'expected exactly 1 Playground link', pg_links)
            relpath = known.get(mod_name)
            assert relpath, (n, ko, mod_name, 'unknown module path')
            assert_playground_module_url(pg_links[0], base_url, project, relpath)
        else:
            assert not card['has_card_actions'], (n, ko, expected_mod, 'unexpected .lean-card-actions when disabled')
            assert len(pg_links) == 0, (n, ko, expected_mod, 'unexpected Playground link when disabled', pg_links)


def check_chapter_ui(n, text, parsed, ko, site, slug):
    """Verify UI layers, chapterGuide, .lean-meta, appendices, redundant Lean labels, and Lean cards."""
    redundant = check_redundant_lean_labels(text)
    assert not redundant, (slug, 'redundant Lean label', redundant)
    assert 'static/reader.css' in parsed.styles and 'static/textbook-ui.css' in parsed.styles, (slug, parsed.styles)
    assert parsed.styles.index('static/reader.css') < parsed.styles.index('static/textbook-ui.css'), slug
    assert 'class="chapter-guide"' in text, (slug, 'missing chapter-guide')
    assert 'class="lean-meta"' in text, (slug, 'missing lean-meta')
    exercises_appendices = [
        d for d in parsed.details
        if d.get('class') == 'chapter-appendix' and d.get('data-kind') == 'exercises'
    ]
    solutions_appendices = [
        d for d in parsed.details
        if d.get('class') == 'chapter-appendix' and d.get('data-kind') == 'solutions'
    ]
    assert len(exercises_appendices) == 2 and all('open' in d for d in exercises_appendices), (
        slug, 'exercises and homework must be open by default', exercises_appendices
    )
    assert len(solutions_appendices) == 1 and all('open' not in d for d in solutions_appendices), (
        slug, 'solutions must be collapsed by default', solutions_appendices
    )
    check_lean_formalization_cards(n, text, ko, site)
    check_sidebar_titles(text, slug)


def check_sidebar_titles(text, slug):
    """The chapter's own sidebar entries name its headings as the page body does (no English left in Korean)."""
    def plain(html):
        return re.sub(r'^\d+(?:\.\d+)*\.\s*', '', unescape(re.sub(r'<[^>]*>', '', html)).strip())
    main = text[text.index('<main'):]
    headings = {tag: plain(body) for tag, body in
                re.findall(r'<h[1-3] id="([\w-]+)">(.*?)<span class="permalink-widget', main, re.S)}
    path = re.escape(slug.removesuffix('index.html'))
    links = re.findall(rf'<a href="{path}#([\w-]+)">([^<]*)</a>', text[:text.index('<main')])
    assert links, (slug, 'sidebar section links')
    for tag, title in links:
        if tag in headings:
            assert plain(title) == headings[tag], (slug, 'sidebar title', tag, title, headings[tag])


def check_lean_sources_and_playground(site):
    """Verify grouped lean/index.html, module viewer pages, home banners, and Playground mode."""
    site = Path(site)
    base_url, project = playground_config()
    assert project == EXPECTED_PROJECT, (project, EXPECTED_PROJECT)
    known = lean_module_paths()
    modules = [f'Ch{n:02}' for n in CHAPTERS]

    lean_index = site / 'lean' / 'index.html'
    assert lean_index.is_file(), 'missing lean/index.html'
    assert (site / 'lean' / 'source.css').is_file(), 'missing lean/source.css'
    index_text = lean_index.read_text(encoding='utf-8')
    assert 'id="group-part-1"' in index_text and 'id="group-part-2"' in index_text, 'missing part groups in lean/index.html'
    assert 'class="lean-toolbar"' in index_text, 'missing toolbar in lean/index.html'
    assert CODESPACES_URL in index_text, 'missing Codespaces link in lean/index.html'
    for mod in modules:
        assert f'data-lean-module="{mod}"' in index_text, (mod, 'missing from lean/index.html')

    toolbar_pg = [unescape(h) for h in re.findall(r'<a class="lean-action-btn lean-playground-btn" href="([^"]+)"', index_text)]
    row_pg = [(m, unescape(h)) for m, h in re.findall(r'<li class="lean-module-row" data-lean-module="([^"]+)">.*?<a class="lean-row-playground" href="([^"]+)"', index_text, re.S)]
    if base_url:
        assert len(toolbar_pg) == 1, ('lean/index.html toolbar Playground button count', toolbar_pg)
        assert parse_playground_fragment(toolbar_pg[0], base_url) == {'project': project}
        assert len(row_pg) == len(modules), ('lean/index.html row Playground buttons', len(row_pg))
        for mod, href in row_pg:
            assert_playground_module_url(href, base_url, project, known[mod])
    else:
        assert len(toolbar_pg) == 0, ('unexpected Playground button on lean/index.html', toolbar_pg)
        assert len(row_pg) == 0, ('unexpected row Playground buttons on lean/index.html', row_pg)

    for mod in modules:
        mod_path = site / 'lean' / f'{mod}.html'
        assert mod_path.is_file(), f'missing lean/{mod}.html'
        mod_text = mod_path.read_text(encoding='utf-8')
        assert 'class="lean-toolbar"' in mod_text, mod
        assert '../static/lean-playground.css' in mod_text, mod
        assert '../static/lean-playground.js' in mod_text, mod
        assert 'class="lean-ch-pill"' in mod_text, mod
        assert CODESPACES_URL in mod_text, mod
        mod_pg = [unescape(h) for h in re.findall(r'<a class="lean-action-btn lean-playground-btn" href="([^"]+)"', mod_text)]
        if base_url:
            assert len(mod_pg) == 1, (mod, mod_pg)
            assert_playground_module_url(mod_pg[0], base_url, project, known[mod])
        else:
            assert len(mod_pg) == 0, (mod, mod_pg)

    for rel in ('index.html', 'ko/index.html'):
        home = (site / rel).read_text(encoding='utf-8')
        # The home keeps the preface excerpt and two start buttons; the practice routes are in
        # the preface and the sidebar.
        assert 'class="lean-env-banner"' not in home, (rel, 'home practice banner')
        # The home page has one Playground entry, the start button above the contents.
        home_pg = [unescape(h) for h in re.findall(r'<a class="[^"]*\blean-playground-btn\b[^"]*" href="([^"]+)"', home)]
        if base_url:
            assert len(home_pg) == 1, (rel, home_pg)
            assert parse_playground_fragment(home_pg[0], base_url) == {'project': project}
        else:
            assert len(home_pg) == 0, (rel, home_pg)


def external(url):
    return bool(urlsplit(url).scheme or url.startswith('//'))


def practice_archive(site, names):
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, 'w') as archive:
        for name in names:
            member = zipfile.ZipInfo(name)
            member.create_system = 3
            member.external_attr = 0o100644 << 16
            archive.writestr(member, (site / name).read_bytes())
    return buffer.getvalue()


def resolve(page_path, base, href):
    """Resolve a relative link against the page's <base href> into a site path and fragment."""
    url = urlsplit(href)
    directory = posixpath.dirname(page_path)
    if base:
        directory = posixpath.normpath(posixpath.join(directory, base))
    target = posixpath.normpath(posixpath.join(directory, unquote(url.path))) if url.path else page_path
    if url.path.endswith('/') or target in ('.', ''):
        target = posixpath.join(target, 'index.html') if target not in ('.', '') else 'index.html'
    return target, unquote(url.fragment)


def chapter_section(page, tag):
    """The HTML of the section whose heading has the given ID, up to its closing tag."""
    start = page.index(f'id="{tag}"')
    start = page.rindex('<section>', 0, start)
    depth, i = 0, start
    for match in re.finditer(r'<(/?)section\b', page[start:]):
        depth += -1 if match[1] else 1
        if depth == 0:
            i = start + match.end()
            break
    return page[start:i]


def workbook_revision(pilot, n, starter):
    """Recompute a revision from the published learner project: toolchain, starter, chapters 0..n."""
    entries = [('lean-toolchain', (pilot / 'lean-toolchain').read_text().strip()), ('starter', starter)]
    for k in range(n + 1):
        root = pilot / f'Chapter{k:02}.lean'
        assert root.is_file(), ('workbook environment', root)
        for path in [root, *sorted((pilot / f'Chapter{k:02}').rglob('*.lean'))]:
            entries.append((path.relative_to(pilot).as_posix(), path.read_text()))
    digest = hashlib.sha256()
    for label, text in entries:
        data = text.encode()
        digest.update(f'{label}\n{len(data)}\n'.encode() + data)
    return digest.hexdigest()[:16]


def official_playground_project(pilot):
    """The official Playground project of the published toolchain: lean-vX.Y.Z."""
    toolchain = (pilot / 'lean-toolchain').read_text().strip()
    match = re.fullmatch(r'leanprover/lean4:(v4\.[0-9]+\.[0-9]+)', toolchain)
    assert match, ('lean-toolchain', toolchain)
    return f'lean-{match[1]}'


def check_workbooks(site, n, text, ko, slug, exercises):
    """Each exercise has one workbook view after its starter command, and its descriptor and starters.

    The editor starter is the published learner starter itself; the official Playground
    starter adds the Core files the editor project provides. Both editions share a revision,
    recomputed here from the published learner project (toolchain, starter, chapters 0..n),
    and the official Playground project follows the published toolchain.
    """
    views = WORKBOOK_VIEW.findall(text)
    assert [name for name, _ in views] == exercises, (slug, 'one workbook view per exercise', views)
    assert ('<link rel="stylesheet" href="static/workbook-views.css">'
            '<script type="module" src="static/workbook-views.mjs"></script>') in text, (slug, 'workbook assets')
    edition = 'ko' if ko else 'en'
    for name, path in views:
        assert path == f'{"../../" if ko else "../"}workbooks/chapter-{n:02}/{name}.{edition}.json', (slug, path)
        body = chapter_section(text, name)
        command = re.search(rf'exercises/{n:02}/{name}\.lean[^<]*</pre><div class="workbook"', body)
        assert command, (slug, name, 'workbook view after the starter command')
        folder = site / 'workbooks' / f'chapter-{n:02}'
        data = json.loads((folder / f'{name}.{edition}.json').read_text())
        assert set(data) == WORKBOOK_KEYS, (slug, name, sorted(data))
        assert (data['book'], data['edition'], data['chapter'], data['exercise']) == (
            'lean4-compiler-verification', edition, f'chapter-{n:02}', name), (slug, data)
        pilot = site / 'pilot'
        published = (pilot / 'exercises' / f'{n:02}' / f'{name}.lean').read_text()
        assert data['revision'] == workbook_revision(pilot, n, published), (slug, name, 'revision', data['revision'])
        assert (data['starter'], data['fallbackStarter']) == (f'./{name}.lean', f'./{name}.standalone.lean'), data
        assert data['editor'] == WORKBOOK_EDITOR and data['project'] == EXPECTED_PROJECT, (slug, data)
        assert data['fallbackProject'] == official_playground_project(pilot), (slug, name, data['fallbackProject'])
        other = json.loads((folder / f'{name}.{"en" if ko else "ko"}.json').read_text())
        assert {k: v for k, v in other.items() if k != 'edition'} == {
            k: v for k, v in data.items() if k != 'edition'}, (slug, name, 'editions share a revision')
        starter = (folder / f'{name}.lean').read_bytes()
        assert starter == (site / 'pilot' / 'exercises' / f'{n:02}' / f'{name}.lean').read_bytes(), (slug, name)
        standalone = (folder / f'{name}.standalone.lean').read_text()
        assert not re.search(r'^import ', standalone, re.M), (slug, name, 'official Playground starter imports')
        assert standalone.endswith(re.sub(r'^(?:import [^\n]*\n)+', '', starter.decode())), (slug, name)


def check_intake(panel, slug):
    """Intake attributes appear together and match the Worker contract, or not at all."""
    endpoint, sitekey = panel.get('data-intake-endpoint'), panel.get('data-intake-sitekey')
    assert (endpoint is None) == (sitekey is None), (slug, 'intake attributes')
    if endpoint is not None:
        assert re.fullmatch(r'https://pl-reader-intake\.[a-z0-9-]+\.workers\.dev/submit', endpoint), slug
        assert re.fullmatch(r'[A-Za-z0-9_-]{10,100}', sitekey), slug


DISCUSSION_ATTRIBUTES = {
    'data-repo': r'https://github\.com/Maokami/lean4-compiler-verification',
    'data-discussion-repo-id': r'R_[A-Za-z0-9_-]{4,60}',
    'data-question-category-id': r'DIC_[A-Za-z0-9_-]{4,60}',
    'data-discussion-category': r'General',
    'data-discussion-category-id': r'DIC_[A-Za-z0-9_-]{4,60}',
    'data-english-title': r'[^<>"]+',
}


def check_discussions(panel, text, parsed, slug):
    """The Discussions attributes, panel and script appear together and well formed, or not at all."""
    present = [key for key in DISCUSSION_ATTRIBUTES if key in panel]
    assert present in ([], list(DISCUSSION_ATTRIBUTES)), (slug, 'discussion attributes', present)
    configured = bool(present)
    assert text.count('class="discussion-panel"') == text.count('class="giscus"') == int(configured), slug
    assert ('static/discussion.js' in parsed.scripts) == configured, slug
    for key, pattern in DISCUSSION_ATTRIBUTES.items() if configured else ():
        assert re.fullmatch(pattern, panel[key]), (slug, key)


def check_location(site, path, text, parsed, commit):
    """reader-location.json lists every heading and passage the reader can choose on the page."""
    location = json.loads((site / path).with_name('reader-location.json').read_text())
    assert location['revision'] == commit, path
    anchors = location['anchors']
    assert len(anchors) == len(set(anchors)), (path, 'duplicate anchors')
    headings = re.findall(r'<h[1-3]\b[^>]*\bid="([^"]+)"', text)
    expected = set(parsed.passages) | {h for h in headings if h != 'study-together'}
    assert set(anchors) == expected, (path, sorted(set(anchors) ^ expected)[:5])
    assert all(re.fullmatch(r'[^\s<>]{1,240}', anchor) for anchor in anchors), path


PASSAGE_ID = re.compile(r'-p-([0-9a-f]{12})(?:-\d+)?$')


def check_moved_passages(site, mapping_file):
    """A moved passage key must lead to a passage with the same text hash when one exists.

    Passage IDs end in a hash of the passage text, so an unchanged passage keeps its hash in
    whichever chapter and section it now stands. Pointing such a key at a section or at
    another passage would open the right page at the wrong place.

    A later edit changes the hash of the target passage itself. Its ID is then gone, the
    build opens the target's section instead (`build_site.install_moved_anchors`), and that
    section must exist; another passage that still has the old text elsewhere does not make
    the redirect wrong.

    A table cell in another chapter is not followed. Its text is short ("l+r", a column
    header), and the same words in another chapter's table are not the reader's place: when
    a chapter drops its table, the last copy elsewhere is a different table. A cell in the
    key's own chapter is still followed, so a table that moves between sections keeps its
    links.
    """
    if not mapping_file.exists():
        return
    by_hash, ids, cells = {}, {}, set()
    cell = re.compile(r'<t[dh][^>]*>\s*<p id="([^"]+)"')
    preface = Path(site) / 'preface' / 'index.html'
    if preface.is_file():
        # The preface may hold redirects of its own; its passages do not count for chapter keys.
        ids['preface'] = set(re.findall(r'\bid="([^"]+)"', preface.read_text()))
    for path in sorted(Path(site).glob('chapter-*/index.html')):
        ids[path.parent.name] = set(re.findall(r'\bid="([^"]+)"', path.read_text()))
        cells |= {f'{path.parent.name}/#{anchor}' for anchor in cell.findall(path.read_text())}
        for anchor in ids[path.parent.name]:
            found = PASSAGE_ID.search(anchor)
            if found:
                by_hash.setdefault(found[1], set()).add(f'{path.parent.name}/#{anchor}')
    wrong = []
    for chapter, moved in json.loads(mapping_file.read_text()).items():
        for old, target in moved.items():
            page, _, anchor = target.partition('/#')
            section = PASSAGE_ID.sub('', anchor)
            if section != anchor and anchor not in ids.get(page, ()):
                if section not in ids.get(page, ()):
                    wrong.append(f'{chapter}/#{old} -> {target}, which is gone with its section')
                continue
            found = PASSAGE_ID.search(old)
            # A text that stands in several places (a table cell, a solution link) does not
            # say where the reader was; only a passage with its own text has to be followed.
            if found and len(by_hash.get(found[1], ())) == 1 and target not in by_hash[found[1]]:
                (only,) = by_hash[found[1]]
                if only in cells and not only.startswith(f'{chapter}/#'):
                    continue
                wrong.append(f'{chapter}/#{old} -> {target}, but the passage is at '
                             + ', '.join(sorted(by_hash[found[1]])))
    assert not wrong, 'moved passages lead elsewhere:\n' + '\n'.join(wrong)


def check_published_anchors(site, mapping_file, snapshot_file):
    """Every published section tag and passage ID still leads somewhere in both editions.

    An anchor is fine when its page still has it, or when the page's redirect table has it:
    an entry of `moved-anchors.json`, or the section of a passage whose text changed
    (`build_site.install_moved_anchors`). A waiting Korean page sends its fragment to the
    English page, and a Korean table leaves out targets that wait, as the English one does not.
    """
    site = Path(site)
    moved = json.loads(mapping_file.read_text()) if mapping_file.exists() else {}
    lost = []
    for chapter, published in published_anchors.load(snapshot_file).items():
        tables = {}
        for edition in ('', 'ko/'):
            page = site / f'{edition}{chapter}/index.html'
            text = page.read_text() if page.is_file() else ''
            if '<main' not in text:
                continue
            found = MOVED_TABLE.search(text)
            tables[edition] = set(json.loads(json.loads(found[1]))) if found else set()
            present = set(re.findall(r'\bid="([^"]+)"', text))
            for anchor in sorted(published - present - tables[edition]):
                if edition and (anchor in tables.get('', ()) or anchor in moved.get(chapter, {})):
                    continue
                lost.append(f'{edition}{chapter}/#{anchor}')
    assert not lost, ('published anchors lead nowhere; add them to verso/moved-anchors.json:\n'
                      + '\n'.join(lost[:40]))


MOVED_TABLE = re.compile(r'<script data-textbook-moved-anchors>.*?JSON\.parse\(("(?:[^"\\]|\\.)*")\)', re.S)


def check_moved_tables(site, mapping_file):
    """Each published chapter page redirects every old anchor whose target its edition has.

    A Korean chapter that waits for its translation has no table, and the English table is
    complete; a page keeps an old anchor that it now uses itself (the template skips it).
    """
    if not mapping_file.exists():
        return
    site = Path(site)
    ids = {}

    def anchors(path):
        if path not in ids:
            ids[path] = set(re.findall(r'\b(?:id|name)="([^"]+)"', path.read_text())) if path.is_file() else set()
        return ids[path]

    missing = []
    for source, moved in json.loads(mapping_file.read_text()).items():
        for edition in ('', 'ko/'):
            page = site / f'{edition}{source}/index.html'
            text = page.read_text()
            if '<main' not in text:
                continue
            found = MOVED_TABLE.search(text)
            table = json.loads(json.loads(found[1])) if found else {}
            for old, target in moved.items():
                path, _, anchor = target.partition('#')
                if old in anchors(page) or anchor not in anchors(site / f'{edition}{path}index.html'):
                    continue
                if old not in table:
                    missing.append(f'{edition}{source}/#{old} -> {target}')
    assert not missing, 'redirects missing from published pages:\n' + '\n'.join(missing[:20])


def check_moved_lean(site, mapping_file):
    """Every Lean source page carries the redirects of its moved declarations, to live targets."""
    if not mapping_file.exists():
        return
    lean = Path(site) / 'lean'
    for module, moved in json.loads(mapping_file.read_text()).items():
        text = (lean / f'{module}.html').read_text()
        found = MOVED_TABLE.search(text)
        assert found and json.loads(json.loads(found[1])) == moved, (module, 'moved declaration redirects')
        for old, target in moved.items():
            page, _, anchor = target.partition('#')
            assert anchor in DECL_SPAN_ID_RE.findall((lean / page).read_text()), (module, old, target)


def check(site, names=None):
    site = Path(site)
    names = names if names is not None else [n for n in PRACTICE_LIST.read_text().splitlines() if n.strip()]
    pages = {}

    def page(path):
        if path not in pages:
            pages[path] = Page((site / path).read_text())
        return pages[path]

    # Release files and the book-source-commit stamp.
    release = json.loads((site / 'release.json').read_text())
    commit = release['source_commit']
    assert re.fullmatch(r'[0-9a-f]{40}|unknown', commit), commit
    files = sorted(p.relative_to(site).as_posix() for p in site.rglob('*') if p.is_file())
    assert set(release['sha256']) == set(files) - {'release.json'}, 'release.json file list'
    for name, digest in release['sha256'].items():
        assert hashlib.sha256((site / name).read_bytes()).hexdigest() == digest, name
    for path in site.rglob('*.html'):
        text = path.read_text()
        assert f'<meta name="book-source-commit" content="{commit}">' in text, path
        # Every page names both licenses, and its links reach the published files.
        assert text.count('class="license-notice"') == 1, path
    for name in ('LICENSE', 'LICENSE-CC-BY-4.0.txt', 'licenses/index.html'):
        assert (site / name).is_file(), name
    assert 'Apache License' in (site / 'LICENSE').read_text()[:200]
    assert 'Attribution 4.0 International' in (site / 'LICENSE-CC-BY-4.0.txt').read_text()[:200]
    for asset in STATIC:
        assert (site / 'static' / asset).is_file(), asset

    # Practice files, the deterministic ZIP and both practice pages.
    for name in names:
        assert (site / name).is_file(), name
    assert (site / 'practice.zip').read_bytes() == practice_archive(site, names), 'practice.zip'
    with zipfile.ZipFile(site / 'practice.zip') as archive:
        assert archive.namelist() == names
        # The ZIP carries code only, so it ships the code license and no prose documents.
        members = set(archive.namelist())
        assert 'LICENSE' in members and 'LICENSE-CC-BY-4.0.txt' not in members, 'practice.zip licenses'
        assert all(name == 'LICENSE' or name.startswith('pilot/') and not name.endswith('.md')
                   for name in members), 'practice.zip holds code only'
    for path in ('practice/index.html', 'ko/practice/index.html'):
        listing = page(path)
        assert 'practice.zip' in listing.links, path
        assert set(names) <= set(listing.links), path

    # English chapters and their Korean counterparts.
    for n in CHAPTERS:
        slug = f'chapter-{n:02}/index.html'
        text = (site / slug).read_text()
        english = page(slug)
        assert '<html lang="en">' in text, slug
        assert f'<h1 id="ch{n:02}">' in text, slug
        assert text.index('<div class="split-toc">') < text.index('<div class="split-toc book">'), slug
        assert text.index('<nav class="edition-switch"') > text.index(f'<h1 id="ch{n:02}"'), slug
        assert 'href="practice/index.html"' in text and 'href="glossary/index.html"' in text, slug
        assert len(english.passages) == len(set(english.passages)) >= 5, slug
        assert len(english.ids) == len(set(english.ids)), (slug, 'duplicate IDs')
        nav = re.findall(r'<nav class="prev-next-buttons">(.*?)</nav>', text, re.S)
        assert nav, slug
        previous = PREFACE if n == CHAPTERS[0] else f'chapter-{n - 1:02}/'
        for buttons in nav:
            assert (f'rel="prev" href="{previous}' in buttons or f'rel="prev" href="ko/{previous}' in buttons), slug
            assert (f'rel="next" href="chapter-{n + 1:02}/' in buttons or f'rel="next" href="ko/chapter-{n + 1:02}/' in buttons) == (n < CHAPTERS[-1]), slug
        exercises = re.findall(rf'<h3 id="(C{n:02}-[A-Z]+)">', text)
        assert exercises, slug
        for exercise in exercises:
            body = chapter_section(text, exercise)
            assert f'chapter-{n:02}/index.html#sol-{exercise}"' in body, (slug, exercise, 'solution link')
            assert f'id="sol-{exercise}"' in text, (slug, exercise)
            assert '<details class="reading-detail">' in body or OPEN_HINT.search(body), (slug, exercise, 'hint')
            assert f'pilot/exercises/{n:02}/{exercise}.lean' in names, (exercise, 'starter file')
            assert f'exercises/{n:02}/{exercise}.lean' in text, (slug, exercise, 'starter command')
        assert all('open' not in d for d in english.details if d.get('class') == 'reading-detail'), slug
        assert len(english.feedback) == 1, slug
        panel = english.feedback[0]
        assert panel['data-chapter'] == f'{n:02}' and panel['data-edition'] == 'en', slug
        assert panel['data-revision'] == commit and panel['data-destination'] in ('issue', 'copy'), slug
        assert ('issues/new?template=correction.md' in panel['data-issue-url']) == (panel['data-destination'] == 'issue')
        assert 'static/feedback.js' in english.scripts, slug
        check_intake(panel, slug)
        check_discussions(panel, text, english, slug)
        check_location(site, slug, text, english, commit)
        check_chapter_ui(n, text, english, False, site, slug)
        check_workbooks(site, n, text, False, slug, exercises)

        ko_path = 'ko/' + slug
        korean_text = (site / ko_path).read_text()
        if '<main>' not in korean_text:
            assert re.search(r'<title>번역 (?:갱신 )?대기</title>', korean_text), ko_path
            assert f'id="original" href="../../{slug}"' in korean_text, ko_path
            assert 'location.hash' in korean_text, ko_path
            # The intake Worker rejects passages on pages without a manuscript.
            assert not (site / ko_path).with_name('reader-location.json').exists(), ko_path
            assert re.search(rf'href="ko/(?:index\.html#ch{n:02}|{re.escape(slug)})">한국어 · ', text), slug
            continue
        korean = page(ko_path)
        assert f'href="ko/{slug}">한국어</a>' in text, slug
        assert f'href="{slug}">English</a>' in korean_text, ko_path
        assert '<html lang="ko">' in korean_text and korean.base == '../../', ko_path
        assert korean.passages == english.passages, (ko_path, 'bilingual passage IDs')
        assert re.findall(rf'<h3 id="(C{n:02}-[A-Z]+)">', korean_text) == exercises, ko_path
        for exercise in exercises:
            body = chapter_section(korean_text, exercise)
            assert f'ko/chapter-{n:02}/index.html#sol-{exercise}"' in body, (ko_path, exercise)
            assert f'id="sol-{exercise}"' in korean_text, (ko_path, exercise)
        assert text.count('class="reading-detail"') == korean_text.count('class="reading-detail"'), ko_path
        assert len(korean.feedback) == 1 and korean.feedback[0]['data-edition'] == 'ko', ko_path
        assert korean.feedback[0]['data-revision'] == commit, ko_path
        assert {k: v for k, v in korean.feedback[0].items() if k.startswith('data-intake')} == \
            {k: v for k, v in panel.items() if k.startswith('data-intake')}, ko_path
        # Both editions share the chapter's questions and its giscus thread.
        assert {k: v for k, v in korean.feedback[0].items() if k in DISCUSSION_ATTRIBUTES} == \
            {k: v for k, v in panel.items() if k in DISCUSSION_ATTRIBUTES}, ko_path
        check_discussions(korean.feedback[0], korean_text, korean, ko_path)
        check_location(site, ko_path, korean_text, korean, commit)
        check_chapter_ui(n, korean_text, korean, True, site, ko_path)
        check_workbooks(site, n, korean_text, True, ko_path, exercises)
        assert 'href="ko/practice/index.html"' in korean_text, ko_path
        assert not any('-verso-search/searchIndex' in s for s in korean.scripts), ko_path

    # The preface: both editions, before Chapter 0 in the reading order, Chapter 0 under its own number.
    preface = (site / PREFACE).read_text()
    korean_preface = (site / 'ko' / PREFACE).read_text()
    assert '<h1 id="preface">' in preface, PREFACE
    preface_waits = '<main>' not in korean_preface
    if preface_waits:
        # An English-only change to the preface or its terms: the Korean preface waits like a chapter.
        assert re.search(r'<title>번역 (?:갱신 )?대기</title>', korean_preface), 'ko/' + PREFACE
        assert f'id="original" href="../../{PREFACE}"' in korean_preface, 'ko/' + PREFACE
        assert f'href="ko/{PREFACE}">한국어 · ' in preface, PREFACE
    else:
        assert '<h1 id="preface">' in korean_preface, 'ko/' + PREFACE
        assert f'href="ko/{PREFACE}">한국어</a>' in preface and f'href="{PREFACE}">English</a>' in korean_preface
        assert page('ko/' + PREFACE).passages == page(PREFACE).passages, 'bilingual preface passages'
    for text, prefix in ((preface, ''), (korean_preface, 'ko/')):
        for buttons in re.findall(r'<nav class="prev-next-buttons">(.*?)</nav>', text, re.S):
            assert 'rel="prev"' not in buttons, PREFACE
            assert re.search(rf'rel="next" href="(?:ko/)?chapter-{CHAPTERS[0]:02}/', buttons), PREFACE
    check_zero(site, json.loads(BOOK_JSON.read_text()))

    # Home pages in both editions.
    for relative, alternate in [('index.html', 'ko/index.html'), ('ko/index.html', 'index.html')]:
        home = (site / relative).read_text()
        for element in ('<header>', 'class="split-toc book"', 'class="titlepage"', 'class="course-toc"',
                        'class="prev-next-buttons"', 'class="edition-switch"'):
            assert element in home, (relative, element)
        switch = home.split('class="edition-switch"', 1)[1].split('</nav>', 1)[0]
        assert f'href="{alternate}"' in switch, relative
        practice = 'ko/practice/index.html' if relative.startswith('ko/') else 'practice/index.html'
        assert f'href="{practice}"' in home, relative
        # Without the template banner, the sidebar still leads to the Lean sources and Codespaces.
        assert 'href="lean/index.html"' in home, (relative, 'missing lean/index.html link')
    ko_home = (site / 'ko/index.html').read_text()
    assert page('ko/index.html').base == '../'
    for n in CHAPTERS:
        assert ko_home.count(f'id="ch{n:02}"') == 1, n
    assert f'href="{"" if preface_waits else "ko/"}{PREFACE}"' in ko_home
    assert f'href="{PREFACE}"' in (site / 'index.html').read_text()
    assert 'id="preface-1"' in ko_home

    # Korean search results point to real passages.
    search = json.loads((site / 'ko/search-passages.json').read_text())
    assert any(href.startswith('ko/index.html#preface-') for _, href, _ in search)
    for _, href, snippet in search:
        target = urlsplit(href)
        assert target.path.startswith('ko/') and target.fragment and snippet, href
        assert target.fragment in page(target.path).ids, href
    assert json.loads((site / 'ko/terms.json').read_text()), 'ko/terms.json'

    check_lean_sources_and_playground(site)

    # An old passage address leads to the passage itself wherever its text still is.
    check_moved_passages(site, ROOT / 'moved-anchors.json')
    check_moved_tables(site, ROOT / 'moved-anchors.json')
    check_moved_lean(site, ROOT / 'moved-lean-anchors.json')
    check_published_anchors(site, ROOT / 'moved-anchors.json', published_anchors.SNAPSHOT)

    # No page loads scripts or styles from elsewhere, and internal links resolve.
    for path in sorted(p.relative_to(site).as_posix() for p in site.rglob('*.html')):
        if path.startswith(SKIPPED):
            continue
        current = page(path)
        for url in current.scripts + current.styles:
            assert not external(url), (path, url)
        for href in current.links:
            if external(href) or href.startswith(('mailto:', 'javascript:')) or not href:
                continue
            target, fragment = resolve(path, current.base, href)
            if target.startswith(SKIPPED):
                continue
            assert (site / target).is_file(), (path, href)
            if fragment and target.endswith('.html'):
                assert fragment in page(target).ids, (path, href)
        assert 'maximum-scale=1' not in (site / path).read_text(), path
    return True


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    check(Path(sys.argv[1]))
    print('Site structure checked: both editions, exercises, practice files, links and release metadata.')


if __name__ == '__main__':
    main()
