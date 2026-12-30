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
PART_INTROS = (
    (1, 'part-1', 'Part1Intro', 'Part 1 · The Meaning of Expressions', '제1부 들어가며 · 식의 의미와 검증된 최적화기'),
    (2, 'part-2', 'Part2Intro', 'Part 2 · Translating to a Machine', '제2부 들어가며 · 스택 기계와 코드 생성'),
    (3, 'part-3', 'Part3Intro', 'Part 3 · Safety and Simulation', '제3부 들어가며 · 모양 안전성과 시뮬레이션 사슬'),
)
PART_INTRO_BY_PART = {part: (slug, module, en_title, ko_title)
                      for part, slug, module, en_title, ko_title in PART_INTROS}
PART_INTRO_BY_SLUG = {slug: (part, module, en_title, ko_title)
                      for part, slug, module, en_title, ko_title in PART_INTROS}

# (slug, English label, Korean label).
REFERENCES = (
    ('practice', 'Practice files', '실습 파일'),
    ('lean', 'Lean 4 sources', 'Lean 4 소스'),
    ('glossary', 'Glossary', '영한 용어집'),
    ('contributions', 'Reader contributions', '독자 기여'),
    ('licenses', 'Licenses', '라이선스'),
)


def is_part_intro(unit):
    return isinstance(unit, str) and unit in PART_INTRO_BY_SLUG


def units():
    front = [PREFACE] + [n for n in CHAPTERS if n < PARTS[0][0]]
    yield PREFACE, front[-1], *FRONT, front
    for part_no, (first, last, korean, english) in enumerate(PARTS, 1):
        intro_slug = PART_INTRO_BY_PART[part_no][0]
        yield first, last, korean, english, [intro_slug, *range(first, last + 1)]


def reading_order():
    """The preface, Chapter 0, and each part's introduction followed by its chapters."""
    return [n for *_, chapters in units() for n in chapters]


def source_name(n):
    if n == PREFACE:
        return 'Preface.lean'
    if is_part_intro(n):
        return f'{PART_INTRO_BY_SLUG[n][1]}.lean'
    return f'Ch{n:02}.lean'


@lru_cache(maxsize=None)
def chapter_slug(n):
    if is_part_intro(n):
        return n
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


def part_titles(folder=ROOT / 'ToyJaxBook'):
    result = {}
    for _, slug, module, fallback_en, _ in PART_INTROS:
        path = folder / f'{module}.lean'
        result[slug] = doc_title(path) if path.is_file() else fallback_en
    return result


def page_names(folder=ROOT / 'ToyJaxBook'):
    """Titles of every page in the reading order: the preface, part introductions, and chapters."""
    return {PREFACE: doc_title(folder / source_name(PREFACE)), **part_titles(folder), **titles(folder)}


def label(n, name):
    """How navigation names a page: "1. Title" for a chapter, bare title for preface and part intros."""
    return name if (n == PREFACE or is_part_intro(n)) else f'{n}. {name}'


def chapter_link(n):
    return f'{chapter_slug(n)}/index.html'


def reference_link(slug, ko=False, glossary_ko=True):
    if ko and slug in ('practice', 'contributions'):
        return f'ko/{slug}/index.html'
    if ko and slug == 'glossary' and glossary_ko:
        return 'ko/glossary/index.html'
    return f'{slug}/index.html'


def reader_buttons(page, current, order, names, translated=()):
    """Replace Verso's previous/next buttons with links in reading order."""
    position = order.index(current) if current is not None else -1
    buttons = []
    for rel, offset in [('prev', -1), ('next', 1)]:
        j = position + offset
        if 0 <= j < len(order):
            n = order[j]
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


def course_nav(groups, names, current, sidebar, reference=None, korean_rows=None, glossary_ko=True):
    """The chapter list for the sidebar (sidebar=True) or the home page."""
    ko = korean_rows is not None
    blocks = []
    for first, _, korean, group_label, chapters in groups:
        if ko:
            group_label = korean
        rows = []
        for n in chapters:
            if ko:
                target_id = PREFACE if n == PREFACE else (n if is_part_intro(n) else f'ch{n:02}')
                target = '' if sidebar else f' id="{target_id}"'
                row = korean_rows[n]
                if sidebar and '</a> · ' in row:
                    row = row.split('</a>', 1)[0] + ' <small lang="en" aria-label="영어 원문">EN</small></a>'
                if n == current:
                    row = row.replace('<a ', '<a aria-current="page" ', 1)
                cls = ' class="toc-intro"' if is_part_intro(n) else ''
                rows.append(f'<li{cls}{target}>{row}</li>')
                continue
            active = ' aria-current="page"' if current == n else ''
            if n == PREFACE:
                rows.append(f'<li><a{active} href="{chapter_link(n)}">{html.escape(names[n])}</a></li>')
                continue
            if is_part_intro(n):
                rows.append(f'<li class="toc-intro"><a{active} href="{chapter_link(n)}">'
                            f'<span class="meeting-no">Intro</span> · {html.escape(names[n])}</a></li>')
                continue
            rows.append(f'<li><a{active} href="{chapter_link(n)}"><span class="meeting-no">Chapter {n}</span>'
                        f' · {html.escape(names[n])}</a></li>')
        listing = '<ul>' + ''.join(rows) + '</ul>'
        if sidebar:
            blocks.append(f'<details open><summary>{group_label}</summary>{listing}</details>')
        else:
            blocks.append(f'<section><h3>{group_label}</h3>{listing}</section>')
    ref_title = '참조 자료' if ko else 'Reference materials'
    links = []
    for slug, english, korean in REFERENCES:
        active = ' aria-current="page"' if slug == reference else ''
        links.append(f'<li><a{active} href="{reference_link(slug, ko, glossary_ko=glossary_ko)}">'
                     f'{korean if ko else english}</a></li>')
    listing = '<ul>' + ''.join(links) + '</ul>'
    if sidebar:
        blocks.append(f'<details open><summary>{ref_title}</summary>{listing}</details>')
    else:
        blocks.append(f'<section><h3>{ref_title}</h3>{listing}</section>')
    return '<div class="course-toc">' + ''.join(blocks) + '</div>'


def home_start(ko, chapter_one=None, playground=None):
    """Two start buttons under the home introduction: the first chapter, and Lean itself."""
    chapter_one = chapter_one or chapter_link(1)
    first = '1장부터 읽기 →' if ko else 'Start with Chapter 1 →'
    if playground:
        btn_label = '▶ 브라우저에서 Lean 열기' if ko else '▶ Open Lean in your browser'
        second = (f'<a class="start-button lean-playground-btn" href="{html.escape(playground, quote=True)}"'
                  f' target="_blank" rel="noopener noreferrer">{btn_label} ↗</a>')
    else:
        btn_label = '실습 파일 받기' if ko else 'Get the practice files'
        second = f'<a class="start-button" href="{reference_link("practice", ko)}">{btn_label}</a>'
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
        tag = p.parent.name if (ch is None or ch == PREFACE or is_part_intro(ch)) else f'ch{ch:02}'
        if (ch is not None or tag in references) and not re.search(r'<section>\s*<h1 id=', s):
            s = re.sub(r'(<section>\s*)<h1>', rf'\1<h1 id="{tag}">', s, count=1)
        reference = tag if tag in references else None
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
            book = r'(<div class="split-toc book">.*?<div class="course-toc">.*?</div>\s*</div>)'
            outline = r'(\s*<div class="split-toc">.*?</table>\s*</div>)'
            s, count = re.subn(book + outline, r'\2\1', s, count=1, flags=re.S)
            if count != 1:
                raise ValueError(f'Chapter outline missing in {p}')
            s = address_passages(s)
        p.write_text(s.replace('<html>', '<html lang="en">', 1))
