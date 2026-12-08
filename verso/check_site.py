"""Check the structure of a generated site: both editions, exercises, navigation and release files.

Usage: python3 check_site.py SITE_DIR

The checks read only the generated files, the practice file list and the chapter
count, so they also apply to a site built from another commit.
"""
import hashlib
from html.parser import HTMLParser
import io
import json
from pathlib import Path
import posixpath
import re
import sys
from urllib.parse import unquote, urlsplit
import zipfile

ROOT = Path(__file__).resolve().parent
PRACTICE_LIST = ROOT.parent / 'tools' / 'practice-files.txt'
CHAPTERS = range(1, 6)
STATIC = ('reader.css', 'reader.js', 'feedback.css', 'feedback.js', 'discussion.js', 'korean-search.js')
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
        for buttons in nav:
            assert (f'rel="prev" href="chapter-{n - 1:02}/' in buttons or f'rel="prev" href="ko/chapter-{n - 1:02}/' in buttons) == (n > 1), slug
            assert (f'rel="next" href="chapter-{n + 1:02}/' in buttons or f'rel="next" href="ko/chapter-{n + 1:02}/' in buttons) == (n < CHAPTERS[-1]), slug
        exercises = re.findall(rf'<h3 id="(C{n:02}-[A-Z]+)">', text)
        assert exercises, slug
        for exercise in exercises:
            body = chapter_section(text, exercise)
            assert f'chapter-{n:02}/index.html#sol-{exercise}"' in body, (slug, exercise, 'solution link')
            assert f'id="sol-{exercise}"' in text, (slug, exercise)
            assert '<details class="reading-detail">' in body, (slug, exercise, 'hint')
            assert f'pilot/exercises/{n:02}/{exercise}.lean' in names, (exercise, 'starter file')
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
        assert 'href="ko/practice/index.html"' in korean_text, ko_path
        assert not any('-verso-search/searchIndex' in s for s in korean.scripts), ko_path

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
    ko_home = (site / 'ko/index.html').read_text()
    assert page('ko/index.html').base == '../'
    for n in CHAPTERS:
        assert ko_home.count(f'id="ch{n:02}"') == 1, n
    assert 'id="preface-1"' in ko_home

    # Korean search results point to real passages.
    search = json.loads((site / 'ko/search-passages.json').read_text())
    assert any(href.startswith('ko/index.html#preface-') for _, href, _ in search)
    for _, href, snippet in search:
        target = urlsplit(href)
        assert target.path.startswith('ko/') and target.fragment and snippet, href
        assert target.fragment in page(target.path).ids, href
    assert json.loads((site / 'ko/terms.json').read_text()), 'ko/terms.json'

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
