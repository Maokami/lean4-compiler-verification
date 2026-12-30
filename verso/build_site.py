"""Build the bilingual textbook site into a fresh directory.

The English edition comes from ``lake exe textbook``. This script then rewrites
its navigation, adds passage addresses, renders the current Korean chapters,
part introductions, preface and glossary into ``ko/``, adds the practice files
and pages, adds the unified vNext feedback & Q&A panel to every chapter page,
annotates glossary terms, builds the reader command/xref indexes, writes
``release.json`` and checks the result with ``check_site.py``.

Environment: ``TOYJAX_PUBLIC=1`` is the same as ``--public``. When both
``READER_INTAKE_ENDPOINT`` and ``READER_INTAKE_SITEKEY`` are set, chapter pages
also offer submission through the reader intake Worker (docs/reader-intake.ko.md).
"""
import argparse
import hashlib
from html import escape
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import zipfile

from book_lean import CHAPTERS
from editions import (PART_INTROS, PREFACE, chapter_link, course_nav, page_names, titles, units,
                      update_pages)
from korean_site import check_zero, edition_link, korean_shell, publish
from lean_playground import enhance_lean_playground
from lean_sources import write_lean_sources
from polish import _MOVED_ANCHOR_SCRIPT, apply_moved_anchors, polish_page
import published_anchors
from review_index import chapter_credits, chapter_open_notes, chapter_reviews, write_contributions
from term_popovers import annotate_first_terms
from ui_enhancements import enhance_reader
from workbooks import install_workbooks

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parent
BOOK = ROOT / 'ToyJaxBook'
BOOK_ID = 'lean4-compiler-verification'
PRACTICE_LIST = REPO / 'tools' / 'practice-files.txt'
ISSUE_FORM = 'https://github.com/Maokami/lean4-compiler-verification/issues/new?template=correction.md'
ISSUE_LIST = 'https://github.com/Maokami/lean4-compiler-verification/issues'
DISCUSSIONS = 'https://github.com/Maokami/lean4-compiler-verification/discussions'
SITE_URL = 'https://maokami.github.io/lean4-compiler-verification/'
PDF_RELEASE_BASE = 'https://github.com/Maokami/lean4-compiler-verification/releases/download/pdf-latest'
# The public edition keeps a local draft (or the intake Worker); other builds open the issue form.
DESTINATIONS = ('issue', 'copy')
INTAKE_ENDPOINT = re.compile(r'https://pl-reader-intake\.[a-z0-9-]+\.workers\.dev/submit')
INTAKE_SITEKEY = re.compile(r'[A-Za-z0-9_-]{10,100}')
HTML_OPEN_RE = re.compile(r'<html\b(?![^>]*\bdata-book-id=)([^>]*)>')
READER_SCRIPT = '<script defer="defer" src="static/reader.js"></script>'
JS_CLASS_SCRIPT = "<script>document.documentElement.classList.add('js');</script>"
UNADOPTED_TEMPLATE_ASSETS = ()


def verify_typescript(repo_root=None, *, strict=False):
    base = Path(repo_root) if repo_root is not None else REPO
    ts_build = base / 'ts' / 'build.ts'
    tsconfig = base / 'tsconfig.json'
    if not ts_build.is_file() or not tsconfig.is_file():
        return
    missing = [tool for tool in ('node', 'tsc', 'esbuild') if shutil.which(tool) is None]
    if missing:
        if strict or os.environ.get('REQUIRE_TS_TOOLCHAIN') == '1':
            raise RuntimeError(f"Missing TypeScript build tools: {', '.join(missing)}")
        print(
            f"Note: skipping TypeScript rebuild check ({', '.join(missing)} not in PATH); using checked-in static bundles",
            file=sys.stderr,
        )
        return
    subprocess.run(['tsc', '--noEmit', '-p', str(tsconfig)], cwd=base, check=True)
    subprocess.run(['node', str(ts_build), '--check'], cwd=base, check=True)


def source_commit():
    try:
        commit = subprocess.check_output(
            ['git', 'rev-parse', '--verify', 'HEAD^{commit}'],
            cwd=ROOT, stderr=subprocess.DEVNULL, text=True,
        ).strip()
    except (OSError, subprocess.CalledProcessError):
        commit = ''
    if re.fullmatch(r'[0-9a-f]{40}', commit):
        return commit
    print('Warning: book source commit unavailable; recording unknown', file=sys.stderr)
    return 'unknown'


def practice_files():
    return [line for line in PRACTICE_LIST.read_text().splitlines() if line.strip()]


def copy_practice(site, names, source=REPO):
    for name in names:
        path = source / name
        if path.is_symlink() or path.resolve() != path.absolute():
            raise ValueError(f'linked practice input: {name}')
        (site / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, site / name)


def practice_archive(site, names):
    """Use stable member metadata so rebuilding the same files yields identical bytes."""
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, 'w') as archive:
        for name in names:
            member = zipfile.ZipInfo(name)
            member.create_system = 3
            member.external_attr = 0o100644 << 16
            archive.writestr(member, (site / name).read_bytes())
    return buffer.getvalue()


def practice_groups(names):
    """Group practice files by chapter; files used by every chapter (key None) come first."""
    groups = {None: []}
    for name in names:
        found = re.search(r'(?:Chapter|/)(\d\d)(?:/|\.lean$)', name)
        groups.setdefault(int(found[1]) if found else None, []).append(name)
    return dict(sorted(groups.items(), key=lambda item: -1 if item[0] is None else item[0]))


def first_exercises(ko=False, translated=()):
    """The first exercise of every chapter: {n: (ID, title)}."""
    found = {}
    for n in titles():
        korean = ko and n in translated
        path = BOOK / ('Translations' if korean else '') / f'Ch{n:02}.lean'
        match = re.search(rf'^## (C{n:02}-[A-Z]+) · (.+)$', path.read_text(), re.M)
        if match:
            found[n] = (match[1], match[2])
    return found


def inline_code(text):
    """Escape a heading and show its `code` spans as code."""
    return re.sub(r'`([^`]+)`', r'<code>\1</code>', escape(text))


def practice_body(names, ko, chapter_names, starts=None, translated=()):
    """The main content of the practice page in one edition."""
    starts = starts or {}
    if ko:
        download, common, heading = '실습 전체 다운로드 (ZIP)', '공통 파일', '{n}장 · {name}'
        steps = ('<ol class="practice-steps">'
                 '<li>ZIP을 빈 폴더에 푼다. 저장소 checkout을 써도 된다. Lean 프로젝트는 <code>pilot/</code>에 있다.</li>'
                 '<li><a href="https://lean-lang.org/install/">Lean을 설치</a>하고 프로젝트를 한 번 빌드한다: '
                 '<code>cd pilot</code>, <code>lake build</code>. 검사기를 돌리려면 Python 3도 필요하다.</li>'
                 '<li><code>lake env lean Chapter01/Core.lean</code>을 실행해 출력을 1장 본문의 기대 출력과 비교한다.</li>'
                 '</ol>')
        first_title, first_note = '장별 첫 문항', ('각 장의 연습은 시작 파일을 새 이름으로 복사해 고친 뒤 '
                                                  '<code>python3 check_exercise.py</code>로 검사한다. 명령은 문항마다 본문에 있다.')
        all_files, checks = '전체 파일 목록 ({count}개)', '<code>pilot/checks/</code>는 검사기가 쓰는 판정 파일이다. 고치지 않는다.'
    else:
        download, common, heading = 'Download all practice files (ZIP)', 'Shared files', 'Chapter {n} · {name}'
        steps = ('<ol class="practice-steps">'
                 '<li>Extract the ZIP into an empty folder, or use a checkout of the repository. '
                 'The Lean project is in <code>pilot/</code>.</li>'
                 '<li><a href="https://lean-lang.org/install/">Install Lean</a> and build the project once: '
                 '<code>cd pilot</code>, then <code>lake build</code>. The checker also needs Python 3.</li>'
                 '<li>Run <code>lake env lean Chapter01/Core.lean</code> and compare its output with the expected '
                 'outputs in Chapter 1.</li></ol>')
        first_title, first_note = 'First exercise of each chapter', (
            'For each exercise, copy its starter file under a new name, edit the copy and check it with '
            '<code>python3 check_exercise.py</code>. Each exercise gives its commands in the chapter.')
        all_files, checks = 'All files ({count})', 'The files in <code>pilot/checks/</code> decide whether an answer passes. Do not edit them.'
    parts = [f'<p class="practice-download"><a class="start-button" href="practice.zip">{download}</a></p>', steps]
    rows = []
    for n, (exercise, title) in sorted(starts.items()):
        target = ('ko/' if ko and n in translated else '') + chapter_link(n)
        chapter = escape(heading.format(n=n, name=chapter_names[n]))
        rows.append(f'<li><a href="{target}">{chapter}</a>: '
                    f'<a href="{target}#{exercise}"><code>{exercise}</code> · {inline_code(title)}</a></li>')
    if rows:
        parts.append(f'<h2 id="practice-start">{first_title}</h2><ul class="practice-start">{"".join(rows)}</ul>'
                     f'<p>{first_note}</p>')
    groups = []
    for n, files in practice_groups(names).items():
        if not files:
            continue
        if n is not None:
            target = ('ko/' if ko else '') + chapter_link(n)
            title = f'<a href="{target}">{escape(heading.format(n=n, name=chapter_names[n]))}</a>'
        else:
            title = common
        items = ''.join(f'<li><a href="{escape(name)}"><code>{escape(name)}</code></a></li>' for name in files)
        anchor = 'common' if n is None else f'{n:02}'
        groups.append(f'<section class="practice-files"><h3 id="practice-{anchor}">{title}</h3><ul>{items}</ul></section>')
    summary = escape(all_files.format(count=len(names)))
    parts.append(f'<details class="practice-all"><summary>{summary}</summary><p>{checks}</p>{"".join(groups)}</details>')
    return ''.join(parts)


def practice_page(shell, body, ko, korean_rows=None, glossary_ko=True):
    """Reuse the frame of the English home page, one directory deeper, for the practice page."""
    title = '실습 파일' if ko else 'Practice files'
    page = re.sub(r'<nav class="edition-switch"[^>]*>.*?</nav>', '', shell, flags=re.S)
    page = re.sub(r'<title>[^<]*</title>', f'<title>{title}</title>', page, count=1)
    page = page.replace('<base href="./"', '<base href="./../"', 1)
    start = page.index('<main>')
    end = page.index('</main>', start) + len('</main>')
    main = (f'<main><div class="content-wrapper"><section><h1 id="practice">{title}</h1>'
            f'{body}</section></div></main>')
    page = page[:start] + main + page[end:]
    nav = course_nav(list(units()), page_names(), None, True, 'practice',
                     korean_rows=korean_rows, glossary_ko=glossary_ko)
    page = re.sub(r'<div class="course-toc">.*?</div>', lambda _: nav, page, count=1, flags=re.S)
    if ko:
        page = korean_shell(page, './../', '../../')
        return edition_link(page, 'practice/index.html', 'English', 'en')
    return edition_link(page, 'ko/practice/index.html', '한국어', 'ko')


def write_practice(site, names, korean):
    copy_practice(site, names)
    (site / 'practice.zip').write_bytes(practice_archive(site, names))
    shell = (site / 'index.html').read_text()
    english_names = titles()
    english = practice_body(names, False, english_names, first_exercises())
    ko = practice_body(names, True, korean['names'], first_exercises(True, korean['available']), korean['available'])
    glossary_ko = korean.get('glossary_ko', True)
    pages = {
        site / 'practice' / 'index.html': practice_page(shell, english, False),
        site / 'ko' / 'practice' / 'index.html': practice_page(shell, ko, True, korean['rows'], glossary_ko=glossary_ko),
    }
    for path, page in pages.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(page)


def intake_settings(environ=os.environ):
    """Read READER_INTAKE_ENDPOINT and READER_INTAKE_SITEKEY; intake is off unless both are set."""
    endpoint = environ.get('READER_INTAKE_ENDPOINT', '').strip()
    sitekey = environ.get('READER_INTAKE_SITEKEY', '').strip()
    if not endpoint or not sitekey:
        return None
    if not INTAKE_ENDPOINT.fullmatch(endpoint):
        raise ValueError('READER_INTAKE_ENDPOINT must be the shared https://pl-reader-intake.<account>.workers.dev/submit')
    if not INTAKE_SITEKEY.fullmatch(sitekey):
        raise ValueError('READER_INTAKE_SITEKEY is not a Turnstile site key')
    return {'endpoint': endpoint, 'sitekey': sitekey}


def reader_location(page, commit):
    """The anchors a reader can choose on a chapter page, for the intake Worker's location check."""
    start = page.index('<section>', page.index('<main>'))
    end = page.index('</main>', start)
    body = page[start:end]
    anchors = re.findall(r'<h[1-3]\b[^>]*\bid="([^"]+)"', body)
    anchors += re.findall(r'<(?:p|pre)\b[^>]*\bid="([^"]+)" data-passage', body)
    return {'revision': commit, 'anchors': anchors}


def feedback_panel(number, ko, commit, destination, site_url=SITE_URL, issue_form=ISSUE_FORM, intake=None,
                   discussions=None, title='', reviews=''):
    """The unified chapter 'Questions and feedback' panel backed by static/composer.js and static/study.js.

    Giscus and legacy feedback.js are retired: public questions and resolved Q&A render as
    static 4-state cards via review_index.py and reader.js, while drafts and submissions go
    through composer.js (supporting Worker intake, private GitHub issue handoff, and local copy).
    """
    del discussions  # Retired Giscus configuration; kept in signature for caller compatibility.
    if destination not in DESTINATIONS:
        raise ValueError(f'unknown feedback destination {destination}')
    t = (lambda en, kr: kr) if ko else (lambda en, kr: en)
    if intake:
        help_text = t(
            'Send a question or a correction to the textbook maintainers without a GitHub account, or copy the draft.',
            'GitHub 계정 없이 질문이나 정정 제안을 교재 관리자에게 보내거나 초안을 복사할 수 있습니다.',
        )
        fallback = ''
    elif destination == 'issue':
        help_text = t(
            'Readers with access to the source repository can open the GitHub issue form from the draft. ',
            '원본 저장소 접근 권한이 있는 독자는 초안에서 GitHub 이슈 양식을 열 수 있습니다. ',
        )
        help_text += (f'<a href="{ISSUE_LIST}" target="_blank" rel="noopener noreferrer">'
                      f'{t("Private issue list", "비공개 이슈 목록")}</a>')
        fallback = (f' <a href="{escape(issue_form)}" target="_blank" rel="noopener noreferrer">'
                    f'{t("Open the GitHub correction form", "GitHub 교정 양식 열기")}</a>')
    else:
        help_text = t(
            'The draft stays on this device. Copy it and keep it for later.',
            '초안은 이 기기에만 남습니다. 복사해서 보관하세요.',
        )
        fallback = ''
    slug = f'chapter-{number:02}'
    tag = f'Chapter {number:02}'
    attrs = {
        'class': 'reader-feedback study',
        'lang': 'ko' if ko else 'en',
        'aria-labelledby': 'study-together',
        'data-chapter': f'{number:02}',
        'data-session': f'{number:02}',
        'data-slug': slug,
        'data-tag': tag,
        'data-edition': 'ko' if ko else 'en',
        'data-revision': commit,
        'data-site-url': site_url,
        'data-destination': destination,
        'data-issue-url': issue_form if destination == 'issue' else '',
    }
    if title:
        attrs['data-english-title'] = title
    if intake:
        attrs.update({'data-intake-endpoint': intake['endpoint'], 'data-intake-sitekey': intake['sitekey']})
    attributes = ' '.join(f'{key}="{escape(value)}"' for key, value in attrs.items())
    meta_html = ''
    if reviews:
        meta_html = (
            f'<div class="study-meta"><details class="feedback-progress">'
            f'<summary>{t("Manuscript history", "원고 이력")}</summary>{reviews}</details></div>'
        )
    return (
        f'<aside {attributes}>'
        f'<h2 id="study-together" tabindex="-1">{t("Questions and feedback", "질문과 의견")}</h2>'
        f'<div class="study-actions feedback-actions" hidden>'
        f'<button type="button" data-compose="question">{t("Ask a question", "질문 남기기")}</button>'
        f'<button type="button" data-compose="correction">{t("Suggest a correction", "정정 제안")}</button>'
        f'<button type="button" class="passage-picker">{t("Choose a passage", "문단 선택")}</button></div>'
        f'<p class="feedback-script-off">{t("Turn on JavaScript to write a draft here.", "초안을 쓰려면 JavaScript를 켠다.")}{fallback}</p>'
        f'<p class="feedback-help">{t("Choose a passage or select its text to quote it in the draft. ", "문단을 고르거나 문장을 선택하면 초안에 인용됩니다. ")}{help_text}</p>'
        f'<div id="chapter-discussion" tabindex="-1"><!-- approved-reader-questions --></div>'
        f'<details class="saved" hidden><summary>{t("Saved passages", "저장한 문단")}</summary><div></div></details>'
        f'{meta_html}'
        f'</aside>'
        f'<link rel="stylesheet" href="static/composer.css">'
        f'<script defer src="static/study-math.js"></script>'
        f'<script defer src="static/composer.js"></script>'
        f'<script defer src="static/study.js"></script>'
    )


def fold_section(page, tag, kind, opened=False):
    """Wrap a chapter appendix section (Exercises, Homework, Solutions) in a <details> drawer."""
    start = page.find(f'<section><h2 id="{tag}">')
    if start < 0:
        raise ValueError(f'missing appendix section {tag}')
    heading_end = page.index('</h2>', start) + len('</h2>')
    depth, i = 0, start
    for match in re.finditer(r'<(/?)section\b[^>]*>', page[start:]):
        depth += -1 if match[1] else 1
        if depth == 0:
            i = start + match.end()
            break
    else:
        raise ValueError(f'unclosed appendix section {tag}')
    heading = page[len('<section>') + start:heading_end]
    body = page[heading_end:i - len('</section>')]
    open_attr = ' open' if opened else ''
    return (page[:start] + f'<section><details class="chapter-appendix" data-kind="{kind}"{open_attr}>'
            f'<summary>{heading}</summary>{body}</details></section>' + page[i:])


def fold_solutions(page, number):
    return fold_section(page, f'ch{number:02}-solutions', 'solutions', opened=False)


def fold_appendices(page, number):
    page = fold_section(page, f'ch{number:02}-exercises', 'exercises', opened=True)
    page = fold_section(page, f'ch{number:02}-homework', 'exercises', opened=True)
    return fold_solutions(page, number)


def add_feedback(page, panel):
    """Place the panel after the last previous/next navigation of the chapter."""
    i = page.index('</nav>', page.rindex('<nav class="prev-next-buttons')) + len('</nav>')
    return page[:i] + panel + page[i:]


def finish_chapters(site, commit, destination, site_url, available, intake=None):
    is_public = destination == 'copy'
    for n, title in titles().items():
        for ko in (False, True):
            if ko and n not in available:
                continue
            path = site / ('ko' if ko else '') / chapter_link(n)
            page = path.read_text()
            page, reviews = chapter_reviews(page, n, ko, inject_credits=False, public=is_public)
            page = fold_appendices(page, n)
            page = polish_page(page, is_chapter=True)
            page = chapter_credits(page, n, ko, public=is_public)
            (path.parent / 'reader-location.json').write_text(json.dumps(reader_location(page, commit)) + '\n')
            panel = feedback_panel(n, ko, commit, destination, site_url, intake=intake,
                                   title=title, reviews=reviews)
            page = add_feedback(page, panel)
            path.write_text(chapter_open_notes(page, n, ko, public=is_public))


def settle_home_banner(site):
    for rel in ('index.html', 'ko/index.html'):
        path = site / rel
        page = path.read_text(encoding='utf-8')
        page, count = re.subn(r'<aside class="lean-env-banner"[^>]*>.*?</aside>', '', page, count=1, flags=re.S)
        if count != 1:
            raise ValueError(f'{rel}: the template home banner was not found')
        path.write_text(page, encoding='utf-8')


def polish_non_chapters(site):
    """Apply layout polish (such as scrollable tables) to non-chapter textbook pages."""
    non_chapter_routes = [
        'index.html', 'ko/index.html',
        'practice/index.html', 'ko/practice/index.html',
        'glossary/index.html', 'ko/glossary/index.html',
        'contributions/index.html', 'ko/contributions/index.html',
        'licenses/index.html',
        chapter_link(PREFACE), 'ko/' + chapter_link(PREFACE),
        *(f'{slug}/index.html' for _, slug, *_ in PART_INTROS),
        *(f'ko/{slug}/index.html' for _, slug, *_ in PART_INTROS),
    ]
    for rel in non_chapter_routes:
        path = site / rel
        if path.is_file():
            text = path.read_text(encoding='utf-8')
            if '<main' in text:
                path.write_text(polish_page(text, is_chapter=False), encoding='utf-8')


LICENSE_FILES = ('LICENSE', 'LICENSE-CC-BY-4.0.txt')
CONTRIBUTION = {
    'en': ("By submitting a contribution (a pull request, a correction issue, or a message from the site's"
           " feedback panel), you agree that it may be used under this repository's terms: CC BY 4.0 for"
           " textbook content and Apache-2.0 for code."),
    'ko': ('기여(PR, 정정 Issue, 사이트 의견 창 제출)를 제출하면 저장소 조건(본문 CC BY 4.0,'
           ' 코드 Apache-2.0)으로 쓰이는 데 동의한 것으로 봅니다.'),
}
LICENSE_NOTICE = {
    'en': ('<p>Text and figures: <a href="{root}LICENSE-CC-BY-4.0.txt">CC BY 4.0</a> · '
           'Code: <a href="{root}LICENSE">Apache-2.0</a> · Third-party material keeps its own license '
           '(<a href="{root}static/THIRD-PARTY-NOTICES.txt">third-party notices</a>). ' + CONTRIBUTION['en'] +
           ' <a href="{root}licenses/index.html">License details</a></p>'),
    'ko': ('<p>본문·그림: <a href="{root}LICENSE-CC-BY-4.0.txt">CC BY 4.0</a> · '
           '코드: <a href="{root}LICENSE">Apache-2.0</a> · 제3자 자료는 원래 라이선스를 따릅니다'
           '(<a href="{root}static/THIRD-PARTY-NOTICES.txt">제3자 고지</a>). ' + CONTRIBUTION['ko'] +
           ' <a href="{root}licenses/index.html">라이선스 안내</a></p>'),
}


def add_license_notice(site):
    """Copy the license files and name them at the foot of every page."""
    for name in LICENSE_FILES:
        shutil.copyfile(REPO / name, site / name)
    for page in site.rglob('*.html'):
        html = page.read_text(encoding='utf-8')
        lang = 'ko' if 'lang="ko"' in html[:400] else 'en'
        root = '' if '<base href=' in html else '../' * (len(page.relative_to(site).parts) - 1)
        footer = f'<footer class="license-notice" lang="{lang}">{LICENSE_NOTICE[lang].format(root=root)}</footer>'
        if 'data-workbook-fullscreen' in html:
            html = html.replace('</body>', footer + '</body>', 1)
        elif '</main>' in html:
            html = html.replace('</main>', footer + '</main>', 1)
        else:
            html = html.replace('</html>', footer + '</html>', 1)
        page.write_text(html, encoding='utf-8')


def stamp_pages(site, commit, *, public=False):
    del public
    meta = f'<meta name="book-source-commit" content="{commit}">'
    pdf_attr = f' data-pdf-base="{PDF_RELEASE_BASE}"'
    for page in site.rglob('*.html'):
        html = page.read_text(encoding='utf-8')
        html = HTML_OPEN_RE.sub(rf'<html\1 data-book-id="{BOOK_ID}"{pdf_attr}>', html, count=1)
        if '</head>' in html:
            head_tags = meta + (JS_CLASS_SCRIPT if READER_SCRIPT in html and JS_CLASS_SCRIPT not in html else '')
            html = html.replace('</head>', f'{head_tags}</head>', 1)
        else:
            html = html.replace('<title>', f'{meta}<title>', 1)
        page.write_text(html, encoding='utf-8')


def manifest(site, commit):
    files = sorted(p.relative_to(site).as_posix() for p in site.rglob('*') if p.is_file())
    return {
        'source_commit': commit,
        'lean_version': (ROOT / 'lean-toolchain').read_text().strip(),
        'sha256': {name: hashlib.sha256((site / name).read_bytes()).hexdigest()
                   for name in files if name != 'release.json'},
    }


def render_english(work):
    subprocess.run(['lake', 'build'], cwd=ROOT, check=True)
    subprocess.run(['lake', 'exe', 'textbook', '--output', str(work / 'english')], cwd=ROOT, check=True)
    stage = work / 'english' / 'html-multi'
    for name in UNADOPTED_TEMPLATE_ASSETS:
        (stage / 'static' / name).unlink(missing_ok=True)
    for page in [stage / 'index.html', *stage.glob('*/index.html')]:
        page.write_text(page.read_text().replace(', minimum-scale=1, maximum-scale=1', ''))
    return stage


def install_moved_anchors(stage, mapping_file, available, published_file=None):
    """apply_moved_anchors, also while a Korean chapter waits for its translation."""
    if not mapping_file.exists():
        return

    def unique(pairs):
        if len({key for key, _ in pairs}) != len(pairs):
            raise ValueError(f'Duplicate moved anchor key in {mapping_file}')
        return dict(pairs)

    data = json.loads(mapping_file.read_text(), object_pairs_hook=unique)
    for chapter, published in published_anchors.load(published_file).items():
        page = stage / chapter / 'index.html'
        present = set(re.findall(r'\bid="([^"]+)"', page.read_text())) if page.is_file() else set()
        for anchor in sorted(published - present - data.get(chapter, {}).keys()):
            section = published_anchors.section_of(anchor)
            if section in present:
                data.setdefault(chapter, {})[anchor] = f'{chapter}/#{section}'

    def ready(slug):
        return re.fullmatch(r'chapter-[0-9]{2}', slug) is not None and int(slug[-2:]) in available

    korean = {source: {old: target for old, target in moved.items() if ready(target.split('/')[0])}
              for source, moved in data.items() if ready(source)}
    front = {source: moved for source, moved in data.items()
             if re.fullmatch(r'chapter-[0-9]{2}', source) is None}
    data = {source: moved for source, moved in data.items() if source not in front}

    def settle(edition, table):
        ids = {}
        result = {}
        for source, moved in table.items():
            result[source] = {}
            for old, target in moved.items():
                path, _, anchor = target.partition('#')
                if path not in ids:
                    page = edition / path / 'index.html'
                    ids[path] = set(re.findall(r'\bid="([^"]+)"', page.read_text())) if page.is_file() else set()
                section = re.sub(r'-p-[0-9a-f]{12}(?:-\d+)?$', '', anchor)
                if anchor not in ids[path] and section != anchor and section in ids[path]:
                    target = f'{path}#{section}'
                result[source][old] = target
        return result

    with TemporaryDirectory() as temp:
        temp = Path(temp)
        for name, edition, table in (('english', stage, settle(stage, data)),
                                     ('korean', stage / 'ko', settle(stage / 'ko', korean))):
            view = temp / name
            for page in edition.glob('chapter-*/index.html'):
                for part in ('', 'ko'):
                    link = view / part / page.parent.name / 'index.html'
                    link.parent.mkdir(parents=True, exist_ok=True)
                    link.symlink_to(page)
            (temp / f'{name}.json').write_text(json.dumps(table))
            apply_moved_anchors(view, temp / f'{name}.json')
    install_front_anchors(stage, settle(stage, front))
    install_front_anchors(stage / 'ko', settle(stage / 'ko', front), present_only=True)


def install_front_anchors(edition, table, present_only=False):
    import posixpath
    from urllib.parse import quote
    for source, moved in table.items():
        page = edition / source / 'index.html'
        if present_only and (not page.is_file() or '<main' not in page.read_text()):
            continue
        if not re.fullmatch(r'[a-z][a-z0-9-]*', source) or not page.is_file():
            raise ValueError(f'Moved anchor source page missing: {page}')
        text = page.read_text()
        redirects = {}
        for old, target in moved.items():
            if f'id="{old}"' in text:
                raise ValueError(f'Moved anchor still present on {page}: {old}')
            path, _, anchor = target.partition('#')
            file = edition / path / 'index.html'
            if not file.is_file() or f'id="{anchor}"' not in file.read_text():
                if present_only:
                    continue
                raise ValueError(f'Moved anchor target missing: {file}#{anchor}')
            relative = posixpath.relpath(path, source) + ('/' if path.endswith('/') else '')
            redirects[old] = f"{relative}#{quote(anchor, safe='')}"
        if not redirects:
            continue
        encoded = json.dumps(json.dumps(redirects, ensure_ascii=True)).replace('<', '\\u003c')
        before, end, after = text.rpartition('</body>')
        if not end:
            raise ValueError(f'Missing body close in {page}')
        page.write_text(before + _MOVED_ANCHOR_SCRIPT.replace('REDIRECT_TABLE', encoded) + end + after)


def install_moved_lean_anchors(stage, mapping_file):
    if not mapping_file.exists():
        return
    lean = stage / 'lean'
    for module, moved in json.loads(mapping_file.read_text()).items():
        source = lean / f'{module}.html'
        if not re.fullmatch(r'Ch[0-9]{2}', module) or not source.is_file():
            raise ValueError(f'Moved Lean anchor source page missing: {source}')
        text = source.read_text()
        for old, target in moved.items():
            if f'id="{old}"' in text:
                raise ValueError(f'Moved Lean anchor still declared on {source.name}: {old}')
            page, _, anchor = target.partition('#')
            if not re.fullmatch(r'Ch[0-9]{2}\.html', page) or f'id="{anchor}"' not in (lean / page).read_text():
                raise ValueError(f'Moved Lean anchor target missing: {target}')
        encoded = json.dumps(json.dumps(moved, ensure_ascii=True)).replace('<', '\\u003c')
        before, end, after = text.rpartition('</body>')
        if not end:
            raise ValueError(f'Missing body close in {source}')
        source.write_text(before + _MOVED_ANCHOR_SCRIPT.replace('REDIRECT_TABLE', encoded) + end + after)


def build(out, destination='issue', site_url=SITE_URL, intake=None, discussions=None):
    del discussions  # Retired Giscus config; kept for caller compatibility.
    verify_typescript()
    out = out.absolute()
    if out.exists() or out.is_symlink():
        raise ValueError(f'choose a fresh directory: {out}')
    if not out.parent.is_dir():
        raise ValueError(f'parent directory does not exist: {out.parent}')
    commit = source_commit()
    names = practice_files()
    is_public = destination == 'copy'
    with TemporaryDirectory(dir=out.parent, prefix=f'.{out.name}-') as temp:
        work = Path(temp)
        stage = render_english(work)
        update_pages(stage)
        korean = publish(stage, work)
        write_practice(stage, names, korean)
        finish_chapters(stage, commit, destination, site_url, korean['available'], intake)
        write_contributions(
            stage, korean['names'], korean['rows'], korean['available'],
            glossary_ko=korean.get('glossary_ko', True), public=is_public,
        )
        polish_non_chapters(stage)
        annotate_first_terms(stage, glossary_ko_current=korean.get('glossary_ko', True))
        write_lean_sources(stage, root=ROOT)
        enhance_lean_playground(stage)
        install_workbooks(stage, CHAPTERS, korean['available'])
        enhance_reader(stage)
        settle_home_banner(stage)
        add_license_notice(stage)
        check_zero(stage, json.loads((REPO / '.github' / 'book.json').read_text()))
        install_moved_anchors(stage, ROOT / 'moved-anchors.json', korean['available'])
        install_moved_lean_anchors(stage, ROOT / 'moved-lean-anchors.json')
        stamp_pages(stage, commit, public=is_public)
        (stage / 'release.json').write_text(json.dumps(manifest(stage, commit), indent=2) + '\n')
        import check_site
        check_site.check(stage, names)
        stage.rename(out)
    print(f'Site written to {out}')


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--out', required=True, type=Path, help='fresh output directory')
    parser.add_argument('--public', action='store_true', default=os.environ.get('TOYJAX_PUBLIC') == '1',
                        help='build the public edition: feedback stays a local draft (also TOYJAX_PUBLIC=1)')
    parser.add_argument('--site-url', default=SITE_URL, help='canonical site root used in passage links')
    args = parser.parse_args()
    try:
        build(args.out, 'copy' if args.public else 'issue', args.site_url, intake_settings())
    except (OSError, ValueError, AssertionError, subprocess.CalledProcessError) as error:
        parser.exit(1, f'{type(error).__name__}: {error}\n')


if __name__ == '__main__':
    main()
