"""Build the bilingual textbook site into a fresh directory.

The English edition comes from ``lake exe textbook``. This script then rewrites
its navigation, adds passage addresses, renders the current Korean chapters into
``ko/``, adds the practice files and pages, adds the correction-draft panel to
every chapter page, writes ``release.json`` and checks the result with
``check_site.py``.

Environment: ``TOYJAX_PUBLIC=1`` is the same as ``--public``. When both
``READER_INTAKE_ENDPOINT`` and ``READER_INTAKE_SITEKEY`` are set, chapter pages
also offer submission through the reader intake Worker (docs/reader-intake.ko.md).
When ``DISCUSSIONS_REPO_ID``, ``DISCUSSIONS_CATEGORY_ID`` (Q&A) and
``DISCUSSIONS_CHAPTER_CATEGORY_ID`` (General) are all set, chapter pages also list
the chapter's reader questions from GitHub Discussions and embed a giscus thread.

Everything is staged in a temporary directory next to the
destination and renamed into place only after the checks pass.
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
from urllib.parse import urlencode
import zipfile

from editions import PREFACE, chapter_link, course_nav, page_names, titles, units, update_pages
from korean_site import check_zero, edition_link, korean_shell, publish
from lean_playground import enhance_lean_playground
from lean_sources import write_lean_sources
from polish import _MOVED_ANCHOR_SCRIPT, apply_moved_anchors, polish_page
import published_anchors
from book_lean import CHAPTERS
from workbooks import install_workbooks

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parent
BOOK = ROOT / 'ToyJaxBook'
PRACTICE_LIST = REPO / 'tools' / 'practice-files.txt'
ISSUE_FORM = 'https://github.com/Maokami/lean4-compiler-verification/issues/new?template=correction.md'
ISSUE_LIST = 'https://github.com/Maokami/lean4-compiler-verification/issues'
DISCUSSIONS = 'https://github.com/Maokami/lean4-compiler-verification/discussions'
SITE_URL = 'https://maokami.github.io/lean4-compiler-verification/'
# The public edition keeps a local draft (or the intake Worker); other builds open the issue form.
DESTINATIONS = ('issue', 'copy')
# The reader intake Worker (docs/reader-intake.ko.md). Both values come from the environment.
INTAKE_ENDPOINT = re.compile(r'https://pl-reader-intake\.[a-z0-9-]+\.workers\.dev/submit')
INTAKE_SITEKEY = re.compile(r'[A-Za-z0-9_-]{10,100}')
# GitHub Discussions, as in the PL and DT textbooks: (variable, node ID prefix, role).
DISCUSSION_VARIABLES = (
    ('DISCUSSIONS_REPO_ID', 'R_', 'repo_id'),                           # repository, for giscus
    ('DISCUSSIONS_CATEGORY_ID', 'DIC_', 'question_category_id'),        # "Q&A": reader questions
    ('DISCUSSIONS_CHAPTER_CATEGORY_ID', 'DIC_', 'chapter_category_id'),  # "General": chapter threads
)
DISCUSSION_NODE_ID = r'[A-Za-z0-9_-]{4,60}'
# giscus files a chapter thread in this category the first time a reader comments.
CHAPTER_CATEGORY = 'General'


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
            member.create_system = 3  # Keep the ZIP identical on Windows and Unix.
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
    """The first exercise of every chapter: {n: (ID, title)}.

    The Korean page reads a Korean chapter only when it is published; a waiting chapter
    links to the English chapter, so its ID and title come from the English manuscript.
    """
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
    """The main content of the practice page in one edition: download, three steps, first exercises, files."""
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


def practice_page(shell, body, ko, korean_rows=None):
    """Reuse the frame of the English home page, one directory deeper, for the practice page."""
    title = '실습 파일' if ko else 'Practice files'
    page = re.sub(r'<title>[^<]*</title>', f'<title>{title}</title>', shell, count=1)
    page = page.replace('<base href="./"', '<base href="./../"', 1)
    start = page.index('<main>')
    end = page.index('</main>', start) + len('</main>')
    main = (f'<main><div class="content-wrapper"><section><h1 id="practice">{title}</h1>'
            f'{body}</section></div></main>')
    page = page[:start] + main + page[end:]
    nav = course_nav(list(units()), page_names(), None, True, 'practice', korean_rows=korean_rows)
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
    pages = {
        site / 'practice' / 'index.html': practice_page(shell, english, False),
        site / 'ko' / 'practice' / 'index.html': practice_page(shell, ko, True, korean['rows']),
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


def discussions_settings(environ=os.environ):
    """Read the three DISCUSSIONS_* variables; the Discussions panel is off unless all are set."""
    values = [environ.get(name, '').strip() for name, _, _ in DISCUSSION_VARIABLES]
    if not all(values):
        if any(values):
            missing = ', '.join(name for (name, _, _), value in zip(DISCUSSION_VARIABLES, values) if not value)
            print(f'::warning::Discussions stay off until {missing} is set.', file=sys.stderr)
        return None
    for (name, prefix, _), value in zip(DISCUSSION_VARIABLES, values):
        if not re.fullmatch(re.escape(prefix) + DISCUSSION_NODE_ID, value):
            raise ValueError(f'{name} must be a GitHub node ID starting with {prefix}')
    return {role: value for (_, _, role), value in zip(DISCUSSION_VARIABLES, values)}


def discussion_panel(number, ko, title):
    """Reader questions (Q&A) and the giscus chapter thread (General); static/discussion.js loads both on open."""
    t = (lambda en, kr: kr) if ko else (lambda en, kr: en)
    tag = f'[Chapter {number:02}]'

    def link(text, path='', **query):
        href = escape(DISCUSSIONS + path + ('?' + urlencode(query) if query else ''))
        return f'<a href="{href}" target="_blank" rel="noopener noreferrer">{text}</a>'

    questions = 'category:"Q&A" "' + tag + '"'
    unanswered = 'category:"Q&A" is:unanswered "' + tag + '"'
    thread = f'category:"{CHAPTER_CATEGORY}" "Chapter {number:02}"'
    body = f'Chapter: {number:02}\nEdition: {"ko" if ko else "en"}\n\nQuestion:\n'
    return (f'<details class="discussion-panel"><summary>{t("Reader questions and discussion", "독자 질문과 토론")}</summary>'
            f'<div class="chapter-questions"><h3>{t("Questions from readers", "독자 질문")}</h3>'
            '<div class="question-feed" aria-live="polite"></div>'
            f'<p><button type="button" class="refresh-questions" hidden>{t("Refresh", "새로고침")}</button> '
            f'{link(t("All chapter questions", "이 장의 질문 전체"), discussions_q=questions)} · '
            f'{link(t("Unanswered questions", "답변을 기다리는 질문"), discussions_q=unanswered)} · '
            f'{link(t("Ask on GitHub Discussions", "GitHub Discussions에 질문하기"), "/new", category="q-a", title=tag + " ", body=body)}</p></div>'
            f'<div class="chapter-thread"><h3>{t("Chapter discussion", "장 토론")}</h3>'
            f'<p class="discussion-help">{t("Sign in with GitHub to comment. ", "GitHub 계정으로 로그인하면 댓글을 쓸 수 있다. ")}'
            f'{link(t("Open on GitHub", "GitHub에서 열기"), discussions_q=thread)}</p>'
            '<div class="giscus"></div></div>'
            '<script defer src="static/discussion.js"></script></details>')


def reader_location(page, commit):
    """The anchors a reader can choose on a chapter page, for the intake Worker's location check."""
    start = page.index('<section>', page.index('<main>'))
    end = page.index('</main>', start)
    body = page[start:end]
    anchors = re.findall(r'<h[1-3]\b[^>]*\bid="([^"]+)"', body)
    anchors += re.findall(r'<(?:p|pre)\b[^>]*\bid="([^"]+)" data-passage', body)
    return {'revision': commit, 'anchors': anchors}


def feedback_panel(number, ko, commit, destination, site_url=SITE_URL, issue_form=ISSUE_FORM, intake=None,
                   discussions=None, title=''):
    """The chapter's "Questions and feedback" panel, laid out as in the PL textbook.

    It offers a question, a correction and a passage picker. static/feedback.js reads the
    data attributes and writes the draft. With ``discussions`` it also holds the reader
    questions and the giscus chapter thread; ``title`` is the English chapter title,
    so both editions share one thread.
    """
    if destination not in DESTINATIONS:
        raise ValueError(f'unknown feedback destination {destination}')
    t = (lambda en, kr: kr) if ko else (lambda en, kr: en)
    if intake:
        help_text = t('You can send a question or a correction to the textbook maintainers without a GitHub account, or copy the draft.',
                      'GitHub 계정 없이 질문이나 정정 제안을 교재 관리자에게 보내거나 초안을 복사할 수 있다.')
        fallback = ''
    elif destination == 'issue':
        help_text = t('Readers with access to the source repository can open the GitHub issue form from the draft. ',
                      '원본 저장소 접근 권한이 있는 독자는 초안에서 GitHub 이슈 양식을 열 수 있다. ')
        help_text += (f'<a href="{ISSUE_LIST}" target="_blank" rel="noopener noreferrer">'
                      f'{t("Private issue list", "비공개 이슈 목록")}</a>')
        fallback = (f' <a href="{escape(issue_form)}" target="_blank" rel="noopener noreferrer">'
                    f'{t("Open the GitHub correction form", "GitHub 교정 양식 열기")}</a>')
    else:
        help_text = t('The draft stays on this device. Copy it and keep it for later.',
                      '초안은 이 기기에만 남는다. 복사해서 보관한다.')
        fallback = ''
    attrs = {
        'class': 'reader-feedback study', 'lang': 'ko' if ko else 'en', 'aria-labelledby': 'study-together',
        'data-chapter': f'{number:02}', 'data-edition': 'ko' if ko else 'en', 'data-revision': commit,
        'data-site-url': site_url, 'data-destination': destination,
        'data-issue-url': issue_form if destination == 'issue' else '',
    }
    if intake:
        attrs.update({'data-intake-endpoint': intake['endpoint'], 'data-intake-sitekey': intake['sitekey']})
    if discussions:
        attrs.update({
            'data-repo': DISCUSSIONS.removesuffix('/discussions'), 'data-english-title': title,
            'data-discussion-repo-id': discussions['repo_id'],
            'data-question-category-id': discussions['question_category_id'],
            'data-discussion-category': CHAPTER_CATEGORY,
            'data-discussion-category-id': discussions['chapter_category_id'],
        })
    attributes = ' '.join(f'{key}="{escape(value)}"' for key, value in attrs.items())
    return (f'<aside {attributes}>'
            f'<h2 id="study-together" tabindex="-1">{t("Questions and feedback", "질문과 의견")}</h2>'
            f'<div class="study-actions feedback-actions" hidden>'
            f'<button type="button" data-compose="question">{t("Ask a question", "질문하기")}</button>'
            f'<button type="button" data-compose="correction">{t("Suggest a correction", "정정 제안")}</button>'
            f'<button type="button" class="passage-picker">{t("Choose a passage", "문단 선택")}</button></div>'
            f'<p class="feedback-script-off">{t("Turn on JavaScript to write a draft here.", "초안을 쓰려면 JavaScript를 켠다.")}{fallback}</p>'
            f'<p class="feedback-help">{t("Choose a passage or select its text to quote it in the draft. ", "문단을 고르거나 문장을 선택하면 초안에 인용된다. ")}{help_text}</p>'
            f'{discussion_panel(number, ko, title) if discussions else ""}'
            '</aside><link rel="stylesheet" href="static/feedback.css"><script defer src="static/feedback.js"></script>')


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
    """Fold the chapter's closing Solutions section, as the PL textbook folds its appendices."""
    return fold_section(page, f'ch{number:02}-solutions', 'solutions', opened=False)


def fold_appendices(page, number):
    """Keep Exercises and Homework open by default and fold the closing Solutions section."""
    page = fold_section(page, f'ch{number:02}-exercises', 'exercises', opened=True)
    page = fold_section(page, f'ch{number:02}-homework', 'exercises', opened=True)
    return fold_solutions(page, number)


def add_feedback(page, panel):
    """Place the panel after the last previous/next navigation of the chapter."""
    i = page.index('</nav>', page.rindex('<nav class="prev-next-buttons">')) + len('</nav>')
    return page[:i] + panel + page[i:]


def finish_chapters(site, commit, destination, site_url, available, intake=None, discussions=None):
    for n, title in titles().items():
        for ko in (False, True):
            if ko and n not in available:
                continue
            path = site / ('ko' if ko else '') / chapter_link(n)
            page = fold_appendices(path.read_text(), n)
            page = polish_page(page, is_chapter=True)
            (path.parent / 'reader-location.json').write_text(json.dumps(reader_location(page, commit)) + '\n')
            panel = feedback_panel(n, ko, commit, destination, site_url, intake=intake,
                                   discussions=discussions, title=title)
            path.write_text(add_feedback(page, panel))


def settle_home_banner(site):
    """Leave the home pages with the preface excerpt, the two start buttons and the contents.

    The template adds a practice environment banner to each home page. Its routes (the Lean
    sources page and Codespaces) are in the preface and the sidebar, so the home drops it.
    """
    for rel in ('index.html', 'ko/index.html'):
        path = site / rel
        page = path.read_text(encoding='utf-8')
        page, count = re.subn(r'<aside class="lean-env-banner"[^>]*>.*?</aside>', '', page, count=1, flags=re.S)
        if count != 1:
            raise ValueError(f'{rel}: the template home banner was not found')
        path.write_text(page, encoding='utf-8')


def polish_non_chapters(site):
    """Apply layout polish (such as scrollable tables) to non-chapter textbook pages."""
    for rel in ('index.html', 'ko/index.html', 'practice/index.html', 'ko/practice/index.html',
                'glossary/index.html', 'licenses/index.html', chapter_link(PREFACE), 'ko/' + chapter_link(PREFACE)):
        path = site / rel
        if path.is_file():
            path.write_text(polish_page(path.read_text(encoding='utf-8'), is_chapter=False), encoding='utf-8')


# Repository license files published at the site root, next to the footer that names them.
LICENSE_FILES = ('LICENSE', 'LICENSE-CC-BY-4.0.txt')
CONTRIBUTION = {
    'en': ('By submitting a contribution (a pull request, a correction issue, or a message from the site\'s'
           ' feedback panel), you agree that it may be used under this repository\'s terms: CC BY 4.0 for'
           ' textbook content and Apache-2.0 for code.'),
    'ko': ('기여(PR, 정정 Issue, 사이트 의견 창 제출)를 제출하면 저장소 조건(본문 CC BY 4.0,'
           ' 코드 Apache-2.0)으로 쓰이는 데 동의한 것으로 봅니다.'),
}
# The footer of the PL textbook: the two licenses, third-party notices and the contribution terms.
LICENSE_NOTICE = {
    'en': ('<p>Text and figures: <a href="{root}LICENSE-CC-BY-4.0.txt">CC BY 4.0</a> · '
           'Code: <a href="{root}LICENSE">Apache-2.0</a> · Third-party material keeps its own license '
           '(<a href="{root}licenses/index.html">third-party notices</a>). ' + CONTRIBUTION['en'] +
           ' <a href="{root}licenses/index.html">License details</a></p>'),
    'ko': ('<p>본문·그림: <a href="{root}LICENSE-CC-BY-4.0.txt">CC BY 4.0</a> · '
           '코드: <a href="{root}LICENSE">Apache-2.0</a> · 제3자 자료는 원래 라이선스를 따릅니다'
           '(<a href="{root}licenses/index.html">제3자 고지</a>). ' + CONTRIBUTION['ko'] +
           ' <a href="{root}licenses/index.html">라이선스 안내</a></p>'),
}


def add_license_notice(site):
    """Copy the license files and name them at the foot of every page."""
    for name in LICENSE_FILES:
        shutil.copyfile(REPO / name, site / name)
    for page in site.rglob('*.html'):
        html = page.read_text(encoding='utf-8')
        lang = 'ko' if 'lang="ko"' in html[:400] else 'en'
        # Pages with a <base> resolve links from the site root; the Korean waiting pages do not.
        root = '' if '<base href=' in html else '../' * (len(page.relative_to(site).parts) - 1)
        footer = f'<footer class="license-notice" lang="{lang}">{LICENSE_NOTICE[lang].format(root=root)}</footer>'
        if 'data-workbook-fullscreen' in html:
            # The full-screen workbook fills its <main> with the editor, so the notice follows it.
            html = html.replace('</body>', footer + '</body>', 1)
        elif '</main>' in html:
            html = html.replace('</main>', footer + '</main>', 1)
        else:
            html = html.replace('</html>', footer + '</html>', 1)
        page.write_text(html, encoding='utf-8')


def stamp_pages(site, commit):
    meta = f'<meta name="book-source-commit" content="{commit}">'
    for page in site.rglob('*.html'):
        html = page.read_text(encoding='utf-8')
        if '</head>' in html:
            html = html.replace('</head>', f'{meta}</head>', 1)
        else:
            # Korean waiting pages omit the head tags.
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


# Template v0.5.1 static assets are now adopted by the built site (PM item 213),
# and so are the v0.7.1 workbook views of the exercises (workbooks.py).
UNADOPTED_TEMPLATE_ASSETS = ()


def render_english(work):
    subprocess.run(['lake', 'build'], cwd=ROOT, check=True)
    subprocess.run(['lake', 'exe', 'textbook', '--output', str(work / 'english')], cwd=ROOT, check=True)
    stage = work / 'english' / 'html-multi'
    for name in UNADOPTED_TEMPLATE_ASSETS:
        (stage / 'static' / name).unlink(missing_ok=True)
    for page in [stage / 'index.html', *stage.glob('*/index.html')]:
        # Let readers zoom on phones.
        page.write_text(page.read_text().replace(', minimum-scale=1, maximum-scale=1', ''))
    return stage


def install_moved_anchors(stage, mapping_file, available, published_file=None):
    """apply_moved_anchors, also while a Korean chapter waits for its translation.

    The template installs one redirect table per chapter in both editions and requires every
    target in both. A waiting Korean page has neither the targets nor a body to hold the
    script, and it already sends the reader's fragment to the English page. So each edition
    gets its own table: the English one in full, the Korean one with the entries whose source
    and target pages are published in Korean.
    """
    if not mapping_file.exists():
        return

    def unique(pairs):
        if len({key for key, _ in pairs}) != len(pairs):
            raise ValueError(f'Duplicate moved anchor key in {mapping_file}')
        return dict(pairs)

    data = json.loads(mapping_file.read_text(), object_pairs_hook=unique)
    # An edit gives a published passage a new ID. Unless the table moves its old ID elsewhere,
    # the old link opens the section that the passage still stands in.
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
    # The template installs tables on chapter pages only; other pages (the preface) get theirs
    # from install_front_anchors.
    front = {source: moved for source, moved in data.items()
             if re.fullmatch(r'chapter-[0-9]{2}', source) is None}
    data = {source: moved for source, moved in data.items() if source not in front}

    def settle(edition, table):
        # A passage ID ends in a hash of its text, so editing a target passage later removes
        # the ID. Such a redirect then opens the passage's section, which keeps its tag.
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
        # The template walks an English and a Korean edition. Each call gets a view of the site
        # in which both are one edition, so every page is written once, through its link.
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
    # A Korean preface that waits for its translation has none of the targets and sends the
    # reader to the English page, so the Korean table keeps only the targets it has.
    install_front_anchors(stage / 'ko', settle(stage / 'ko', front), present_only=True)


def install_front_anchors(edition, table, present_only=False):
    """Install the redirect script of `apply_moved_anchors` on a page that is not a chapter.

    Each key of `table` names a page directory of the edition, such as `preface`; every target
    must be present in the same edition, or with `present_only` is left out when it is not.
    """
    import posixpath
    from urllib.parse import quote
    for source, moved in table.items():
        page = edition / source / 'index.html'
        if present_only and not page.is_file():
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
    """Redirect declaration anchors of the Lean source pages that moved to another module.

    The template's installer handles chapter pages only, so the same redirect script is
    installed here in lean/ChNN.html. A key must be gone from its page and its target present.
    """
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
    out = out.absolute()
    if out.exists() or out.is_symlink():
        raise ValueError(f'choose a fresh directory: {out}')
    if not out.parent.is_dir():
        raise ValueError(f'parent directory does not exist: {out.parent}')
    commit = source_commit()
    names = practice_files()
    with TemporaryDirectory(dir=out.parent, prefix=f'.{out.name}-') as temp:
        work = Path(temp)
        stage = render_english(work)
        update_pages(stage)
        korean = publish(stage, work)
        write_practice(stage, names, korean)
        finish_chapters(stage, commit, destination, site_url, korean['available'], intake, discussions)
        polish_non_chapters(stage)
        write_lean_sources(stage, root=ROOT)
        enhance_lean_playground(stage)
        # Each exercise opens in the browser with autosave, next to its starter command.
        install_workbooks(stage, CHAPTERS, korean['available'])
        settle_home_banner(stage)
        add_license_notice(stage)
        check_zero(stage, json.loads((REPO / '.github' / 'book.json').read_text()))
        # Old addresses of sections and passages that moved when chapters were split and renumbered.
        install_moved_anchors(stage, ROOT / 'moved-anchors.json', korean['available'])
        install_moved_lean_anchors(stage, ROOT / 'moved-lean-anchors.json')
        stamp_pages(stage, commit)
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
        build(args.out, 'copy' if args.public else 'issue', args.site_url, intake_settings(), discussions_settings())
    except (OSError, ValueError, AssertionError, subprocess.CalledProcessError) as error:
        parser.exit(1, f'{type(error).__name__}: {error}\n')


if __name__ == '__main__':
    main()
