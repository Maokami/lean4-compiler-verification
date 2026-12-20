"""Apply the book's chapter order and reader navigation to the rendered Verso editions."""
from functools import lru_cache
import html
from pathlib import Path
import re

from book_lean import CHAPTERS
from passages import address_passages

ROOT = Path(__file__).resolve().parent
TITLE = 'Lean 4 and Compiler Verification'
KOREAN_TITLE = 'Lean 4와 컴파일러 검증'
# The preface and Chapter 0 come before the parts. The preface is a page without a number.
PREFACE = 'preface'
FRONT = ('시작하기', 'Getting Started')
PARTS = (
    (1, 5, '제1부 식의 의미', 'Part 1 · The Meaning of Expressions'),
    (6, 7, '제2부 기계로 옮기기', 'Part 2 · Translating to a Machine'),
    (8, 10, '제3부 안전성과 시뮬레이션', 'Part 3 · Safety and Simulation'),
)
# (slug, English label, Korean label). The practice pages exist in both editions;
# the glossary and the license page are published once, in English.
REFERENCES = (
    ('practice', 'Practice files', '실습 파일'),
    ('lean', 'Lean 4 sources', 'Lean 4 소스'),
    ('glossary', 'Glossary', '영한 용어집'),
    ('licenses', 'Licenses', '라이선스'),
)


def units():
    front = [PREFACE] + [n for n in CHAPTERS if n < PARTS[0][0]]
    yield PREFACE, front[-1], *FRONT, front
    for first, last, korean, english in PARTS:
        yield first, last, korean, english, range(first, last + 1)


def reading_order():
    """The preface, then every chapter in order: the previous/next buttons follow it."""
    return [n for *_, chapters in units() for n in chapters]


def source_name(n):
    return 'Preface.lean' if n == PREFACE else f'Ch{n:02}.lean'


@lru_cache(maxsize=None)
def chapter_slug(n):
    source = (ROOT / 'ToyJaxBook' / source_name(n)).read_text()
    return re.search(r'^file := "([^"]+)"$', source, re.M)[1]


def bare_title(title):
    """A chapter title without the number that Chapter 0 writes by hand (Verso numbers the others)."""
    return re.sub(r'^0(?:\.|장)\s+', '', title)


def doc_title(path):
    return bare_title(re.search(r'^#doc \(Manual\) "([^"]+)"', path.read_text(), re.M)[1])


def titles(folder=ROOT / 'ToyJaxBook'):
    return {int(p.stem[2:]): doc_title(p)
            for p in sorted(folder.glob('Ch[0-9][0-9].lean')) if int(p.stem[2:]) in CHAPTERS}


def page_names(folder=ROOT / 'ToyJaxBook'):
    """Titles of every page in the reading order: the preface and the chapters."""
    return {PREFACE: doc_title(folder / source_name(PREFACE)), **titles(folder)}


def label(n, name):
    """How navigation names a page: "1. Title" for a chapter, the bare title for the preface."""
    return name if n == PREFACE else f'{n}. {name}'


def chapter_link(n):
    return f'{chapter_slug(n)}/index.html'


def reference_link(slug, ko=False):
    return f'{"ko/" if ko and slug == "practice" else ""}{slug}/index.html'


def reader_buttons(page, current, order, names, translated=()):
    """Replace Verso's previous/next buttons with links in chapter order."""
    position = order.index(current) if current is not None else -1
    buttons = []
    for rel, offset in [('prev', -1), ('next', 1)]:
        j = position + offset
        if 0 <= j < len(order):
            n = order[j]
            # Both editions number chapters as the PL textbook does: "1. Title".
            where = f'<span class="where">{html.escape(label(n, names[n]))}</span>'
            arrow = '<span class="arrow">←</span>' if offset < 0 else '<span class="arrow">→</span>'
            body = arrow + where if offset < 0 else where + arrow
            target = ('ko/' if n in translated else '') + chapter_link(n)
            buttons.append(f'<a class="local-button active" rel="{rel}" href="{target}">{body}</a>')
        else:
            buttons.append('<div></div>')
    return re.sub(r'<nav class="prev-next-buttons">.*?</nav>',
                  lambda _: '<nav class="prev-next-buttons">' + ''.join(buttons) + '</nav>',
                  page, flags=re.S)


def course_nav(groups, names, current, sidebar, reference=None, korean_rows=None):
    """The chapter list for the sidebar (sidebar=True) or the home page."""
    ko = korean_rows is not None
    blocks = []
    for first, _, korean, label, chapters in groups:
        if ko:
            label = korean
        rows = []
        for n in chapters:
            if ko:
                target = '' if sidebar else f' id="{PREFACE if n == PREFACE else f"ch{n:02}"}"'
                row = korean_rows[n]
                if sidebar and '</a> · ' in row:
                    row = row.split('</a>', 1)[0] + ' <small lang="en" aria-label="영어 원문">EN</small></a>'
                if n == current:
                    row = row.replace('<a ', '<a aria-current="page" ', 1)
                rows.append(f'<li{target}>{row}</li>')
                continue
            active = ' aria-current="page"' if current == n else ''
            if n == PREFACE:
                rows.append(f'<li><a{active} href="{chapter_link(n)}">{html.escape(names[n])}</a></li>')
                continue
            rows.append(f'<li><a{active} href="{chapter_link(n)}"><span class="meeting-no">Chapter {n}</span>'
                        f' · {html.escape(names[n])}</a></li>')
        listing = '<ul>' + ''.join(rows) + '</ul>'
        if sidebar:
            blocks.append(f'<details open><summary>{label}</summary>{listing}</details>')
        else:
            blocks.append(f'<section><h3>{label}</h3>{listing}</section>')
    ref_title = '참조 자료' if ko else 'Reference materials'
    links = []
    for slug, english, korean in REFERENCES:
        active = ' aria-current="page"' if slug == reference else ''
        links.append(f'<li><a{active} href="{reference_link(slug, ko)}">{korean if ko else english}</a></li>')
    listing = '<ul>' + ''.join(links) + '</ul>'
    if sidebar:
        blocks.append(f'<details open><summary>{ref_title}</summary>{listing}</details>')
    else:
        blocks.append(f'<section><h3>{ref_title}</h3>{listing}</section>')
    return '<div class="course-toc">' + ''.join(blocks) + '</div>'


def home_start(ko, chapter_one=None, playground=None):
    """Two start buttons under the home introduction: the first chapter, and Lean itself.

    The second button opens the Lean Playground when the build has one and the practice
    files otherwise, so the home page never offers a Playground that does not exist.
    """
    chapter_one = chapter_one or chapter_link(1)
    first = '1장부터 읽기 →' if ko else 'Start with Chapter 1 →'
    if playground:
        label = '▶ 브라우저에서 Lean 열기' if ko else '▶ Open Lean in your browser'
        second = (f'<a class="start-button lean-playground-btn" href="{html.escape(playground, quote=True)}"'
                  f' target="_blank" rel="noopener noreferrer">{label} ↗</a>')
    else:
        label = '실습 파일 받기' if ko else 'Get the practice files'
        second = f'<a class="start-button" href="{reference_link("practice", ko)}">{label}</a>'
    return (f'<p class="home-start"><a class="start-button" href="{chapter_one}">{first}</a> '
            f'{second}</p>')


def insert_home_start(page, block):
    """Put the start buttons right before the home page's table of contents."""
    page, count = re.subn(r'(<h2>\s*(?:Contents|차례)\s*</h2>)', lambda m: block + m[1], page, count=1)
    if count != 1:
        raise ValueError('Home contents heading missing')
    return page


def playground_home():
    """The Playground workspace link of this build, or None when no Playground is configured."""
    from lean_playground import playground_config, playground_link
    url, project = playground_config()
    return playground_link(url, project) if url else None


def update_pages(site):
    """Rewrite the navigation of the English edition and address its chapter passages."""
    groups = list(units())
    names = page_names()
    order = reading_order()
    by_slug = {chapter_slug(n): n for n in order}
    references = {slug for slug, *_ in REFERENCES}
    for p in [site / 'index.html', *site.glob('*/index.html')]:
        s = p.read_text()
        if 'split-toc book' not in s:
            continue
        ch = by_slug.get(p.parent.name)
        tag = p.parent.name if ch in (None, PREFACE) else f'ch{ch:02}'
        if (ch is not None or tag in references) and not re.search(r'<section>\s*<h1 id=', s):
            # Some Verso releases leave the page heading untagged.
            s = re.sub(r'(<section>\s*)<h1>', rf'\1<h1 id="{tag}">', s, count=1)
        reference = tag if tag in references else None
        # Verso uses a heading div for some releases, so anchor on the first table.
        pattern = r'(<div class="split-toc book">(?:(?!<table>).)*?)<table>.*?</table>'
        s, k = re.subn(pattern, lambda m: m[1] + course_nav(groups, names, ch, True, reference),
                       s, count=1, flags=re.S)
        if k != 1:
            raise ValueError(f'Book navigation missing in {p}')
        if p == site / 'index.html':
            s, k = re.subn(r'<ol class="section-toc">.*?</ol>',
                           lambda m: course_nav(groups, names, ch, False), s, count=1, flags=re.S)
            if k != 1:
                raise ValueError(f'Root navigation missing in {p}')
            s = insert_home_start(s, home_start(False, playground=playground_home()))
        if ch is not None or p == site / 'index.html':
            s = reader_buttons(s, ch, order, names)
        if ch is not None:
            # Keep the heading links for the current chapter first in keyboard and visual order.
            book = r'(<div class="split-toc book">.*?<div class="course-toc">.*?</div>\s*</div>)'
            outline = r'(\s*<div class="split-toc">.*?</table>\s*</div>)'
            s, count = re.subn(book + outline, r'\2\1', s, count=1, flags=re.S)
            if count != 1:
                raise ValueError(f'Chapter outline missing in {p}')
            s = address_passages(s)
        p.write_text(s.replace('<html>', '<html lang="en">', 1))
