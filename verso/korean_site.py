"""Render synchronized Korean chapters, part introductions, preface, and glossary."""
from html import escape
import json
import re
import subprocess

from editions import (KOREAN_TITLE, PART_INTROS, PREFACE, TITLE, bare_title, chapter_link, course_nav,
                      home_start, insert_home_start, is_part_intro, playground_home, reader_buttons,
                      reading_order, units)
from passages import passage_text
from translation import (CHAPTERS, KOREAN, ROOT, chapter_paths, glossary_paths, pair_state, part_paths,
                         preface_paths, states, terms, verify, verify_glossary, verify_part,
                         verify_preface)

BLOCK = re.compile(r'<(?P<tag>p|pre)\b(?P<attrs>[^>]*)>(?P<body>.*?)</(?P=tag)>', re.S)
HEADING = re.compile(r'<h[123](?: id="[^"]*")?>\s*(.*?)<span class="permalink-widget', re.S)
DOC_TITLE = re.compile(r'#doc \(Manual\) "([^"]+)"')
# Section tags of this book: chapter sections, part intros, glossary, exercises and solutions.
SECTION_TAG = re.compile(r'ch(\d\d)(?:-[\w-]+)?|(?:sol-)?C(\d\d)-[A-Z]+')
PART_TAG = re.compile(r'part([123])(?:-[\w-]+)?')


def manuscript(page):
    start = page.index('<section>', page.index('<main>'))
    end = page.rindex('</section>', start, page.index('</main>', start))
    return start, end + len('</section>')


def korean_shell(page, previous_base, new_base):
    """Translate the Verso page frame and replace the English-only search."""
    page = page.replace('<html lang="en">', '<html lang="ko">')
    page = page.replace(f'<base href="{previous_base}"', f'<base href="{new_base}"')
    page = page.replace(f'{TITLE}</h1>', f'{KOREAN_TITLE}</h1>').replace('>Table of Contents<', '>차례<')
    # The upstream full-text index contains the English manuscript only.
    page = re.sub(r'<script[^>]+src="-verso-search/(?:elasticlunr.min|fuzzysort.min|searchIndex|'
                  r'search-config|search-init)\.js"[^>]*></script>', '', page)
    form = ('<form class="korean-search" action="ko/index.html#book-search" role="search">'
            '<input type="search" name="q" required aria-label="한국어판 검색" placeholder="교재 검색">'
            '<button type="submit">검색</button></form>')
    page = page.replace('</header>', form + '</header>', 1)
    # Verso writes these title links as a bare `href`, which resolves to the English home.
    return re.sub(r'href(?:="")?(?= class="(?:header-title|toc-title)")', 'href="ko/index.html"', page)


def korean_links(page, available):
    """Point chapter, part-intro, preface, glossary, and practice links at the Korean edition when published."""
    def chapter(match):
        return f'href="ko/chapter-{match[1]}/' if int(match[1]) in available else match[0]
    page = re.sub(r'href="chapter-(\d\d)/', chapter, page)
    for _, slug, *_ in PART_INTROS:
        if slug in available:
            page = page.replace(f'href="{slug}/', f'href="ko/{slug}/')
    if PREFACE in available:
        page = page.replace(f'href="{chapter_link(PREFACE)}', f'href="ko/{chapter_link(PREFACE)}')
    if 'glossary' in available:
        page = page.replace('href="glossary/index.html', 'href="ko/glossary/index.html')
        page = page.replace('href="glossary/#', 'href="ko/glossary/#')
    page = page.replace('href="contributions/index.html"', 'href="ko/contributions/index.html"')
    return page.replace('href="practice/index.html"', 'href="ko/practice/index.html"')


def page_tag(number):
    if number == PREFACE or is_part_intro(number) or number == 'glossary':
        return str(number)
    return f'ch{number:02}'


def localized_page(en, ko, number, available):
    """Put the Korean manuscript into the English page frame, keeping the English passage IDs.

    ``number`` is a chapter number, ``PREFACE``, a part intro slug, or ``'glossary'``.
    """
    start, end = manuscript(en)
    left, right = manuscript(ko)
    original, translated = en[start:end], ko[left:right]
    english_blocks = list(BLOCK.finditer(original))
    if len(english_blocks) != len(list(BLOCK.finditer(translated))):
        raise ValueError(f'Unit {number}: paragraph alignment failed')
    blocks = iter(english_blocks)

    def align(match):
        reference = next(blocks)
        if reference['tag'] != match['tag']:
            raise ValueError(f'Unit {number}: mismatched paragraph kind')
        return f'<{match["tag"]}{reference["attrs"]}>{match["body"]}</{match["tag"]}>'

    translated = BLOCK.sub(align, translated)
    if not re.search(r'<h1 id=', translated):
        translated = translated.replace('<h1>', f'<h1 id="{page_tag(number)}">', 1)
    shell = en[:start] + '⟪chapter⟫' + en[end:]
    eng_heads, ko_heads = HEADING.findall(original), HEADING.findall(translated)
    if len(eng_heads) != len(ko_heads):
        raise ValueError(f'Unit {number}: heading alignment failed')
    for old, new in zip(eng_heads, ko_heads):
        shell = shell.replace('>' + old.strip() + '<', '>' + new.strip() + '<')
        a, b = [re.sub(r'^\d+(?:\.\d+)*\.\s*', '', s.strip()) for s in (old, new)]
        shell = shell.replace('>' + a + '<', '>' + b + '<')
    page = shell.replace('⟪chapter⟫', translated)
    page = korean_shell(page, './../', '../../')

    def permalink(match):
        name = match[1]
        if name == PREFACE or name.startswith(PREFACE + '-'):
            return f'href="ko/{chapter_link(PREFACE)}#{name}"'
        if name == 'glossary' or name.startswith('glossary-'):
            target_prefix = 'ko/' if 'glossary' in available else ''
            return f'href="{target_prefix}glossary/index.html#{name}"'
        part_match = PART_TAG.fullmatch(name)
        if part_match:
            part_slug = f'part-{part_match[1]}'
            target_prefix = 'ko/' if part_slug in available else ''
            return f'href="{target_prefix}{part_slug}/index.html#{name}"'
        found = SECTION_TAG.fullmatch(name)
        if not found:
            return match[0]
        return f'href="chapter-{found[1] or found[2]}/#{name}"'

    page = re.sub(r'href="find/\?domain=Verso\.Genre\.Manual\.section&amp;name=([\w-]+)"', permalink, page)
    return korean_links(page, available)


def edition_link(page, target, label, lang):
    """Add the language switch below the page heading."""
    current_lang, current_name = ('ko', '한국어') if lang == 'en' else ('en', 'English')
    current = f'<span lang="{current_lang}" aria-current="true">{current_name}</span>'
    alternate = f'<a class="edition-link" lang="{lang}" hreflang="{lang}" href="{target}">{label}</a>'
    choices = current + alternate if current_lang == 'en' else alternate + current
    name = '교재 언어' if current_lang == 'ko' else 'Reading language'
    switch = f'<nav class="edition-switch" aria-label="{name}">{choices}</nav>'
    start = page.index('<main')
    end = page.index('</h1>', start) + len('</h1>')
    return page[:end] + switch + page[end:]


def waiting_page(slug, status, what='장'):
    """A Korean placeholder that sends the reader to the same place in the English page."""
    title = '번역 갱신 대기' if status == 'stale' else '번역 대기'
    reason = (f'원문 또는 용어가 바뀌어 이 {what}의 번역을 다시 대조하고 있습니다.' if status == 'stale'
              else f'이 {what}은 아직 한국어로 옮기지 않았습니다.')
    return ('<!doctype html><html lang="ko"><meta charset="utf-8">'
            '<meta name="viewport" content="width=device-width, initial-scale=1">'
            f'<title>{title}</title><h1>{title}</h1><p>{reason}</p>'
            f'<a id="original" href="../../{slug}/index.html">같은 위치의 영어 원문</a> · '
            '<a href="../index.html">한국어판 목차</a>'
            '<script>document.querySelector("#original").hash=location.hash;</script></html>')


def check_zero(site, book):
    """polish.check_chapter_zero, which needs a Korean chapter 0 page with its manuscript."""
    from html import unescape
    from pathlib import Path
    from polish import check_chapter_zero

    waiting = Path(site) / 'ko' / chapter_link(0)
    if not book.get('chapter_zero') or not waiting.is_file() or '<main' in waiting.read_text():
        return check_chapter_zero(site, book)
    english = (Path(site) / chapter_link(0)).read_text()
    heading = re.search(r'<main\b[^>]*>.*?<h1\b[^>]*>(.*?)</h1>', english, re.S)
    if not heading or not re.match(r'0\.\s+', unescape(re.sub(r'<[^>]*>', '', heading[1])).strip()):
        raise ValueError(f'Chapter 0 heading must start with its manual number: {chapter_link(0)}')


def preface_html():
    """The reviewed Korean preface with numbered paragraph IDs for search results."""
    preface = (KOREAN / 'home.html').read_text()
    paragraphs = iter(range(1, len(re.findall(r'<p>', preface)) + 1))
    return re.sub(r'<p>', lambda _: f'<p id="preface-{next(paragraphs)}">', preface)


def localized_home(english, names, rows, available, glossary_ko=True):
    page = korean_shell(english, './', '../')
    page = page.replace(f'<title>{TITLE}</title>', f'<title>{KOREAN_TITLE}</title>')
    page = re.sub(r'(<div class="titlepage"><h1[^>]*>)\s*' + re.escape(TITLE), rf'\1{KOREAN_TITLE}', page)
    page = page.replace('href="find/?domain=Verso.Genre.Manual.section&amp;name=toy-jax"', 'href="ko/index.html"')
    start = page.index('<p>', page.index('<div class="titlepage">'))
    end = page.index('</div>', start)
    page = page[:start] + korean_links(preface_html(), available) + page[end:]
    page = re.sub(r'<p class="home-start">.*?</p>', '', page, count=1, flags=re.S)
    page = re.sub(r'<h2>\s*Contents</h2>', '<h2>차례</h2>', page, count=1)
    chapter_one = ('ko/' if 1 in available else '') + chapter_link(1)
    page = insert_home_start(page, home_start(True, chapter_one, playground_home()))
    groups = list(units())
    names = {PREFACE: preface_name() if PREFACE in available else bare_title(preface_title()), **names}
    home_rows = {n: row.split('</a>', 1)[0] + ' <small lang="ko">(영어 원문)</small></a>' if '</a> · ' in row else row
                 for n, row in rows.items()}
    page = re.sub(r'<div class="course-toc">.*?</div>',
                  lambda match: course_nav(groups, names, None, '<details' in match[0],
                                           korean_rows=rows if '<details' in match[0] else home_rows,
                                           glossary_ko=glossary_ko),
                  page, flags=re.S)
    page = page.replace('<h2>차례</h2>', '<section id="book-search" hidden></section>'
                        '<script defer src="static/korean-search.js"></script><h2>차례</h2>', 1)
    return reader_buttons(page, None, reading_order(), names, translated=available)


def preface_name():
    return DOC_TITLE.search(preface_paths()[1].read_text())[1]


def preface_title():
    return DOC_TITLE.search(preface_paths()[0].read_text())[1]


def md4lean_library():
    """The shared library that lets the Lean interpreter call Verso's Markdown parser."""
    subprocess.run(['lake', 'build', 'MD4Lean:shared'], cwd=ROOT, check=True)
    return subprocess.check_output(['lake', 'query', 'MD4Lean:shared'], cwd=ROOT, text=True).strip().splitlines()[-1]


def render_translations(work, available, preface=True, part_intros=(), glossary=False):
    """Render the current Korean chapters, preface, part introductions, and glossary."""
    modules = []
    if preface:
        modules.append('ToyJaxBook.Translations.Preface')
    for part_no in sorted(part_intros):
        modules.append(f'ToyJaxBook.Translations.Part{part_no}Intro')
    for n in sorted(available):
        modules.append(f'ToyJaxBook.Translations.Ch{n:02}')
    if glossary:
        modules.append('ToyJaxBook.Translations.Glossary')
    if modules:
        subprocess.run(['lake', 'build', *modules], cwd=ROOT, check=True)

    unnumbered = '\n%%%\nnumber := false\n%%%'
    slots = []
    if preface:
        slots.append('{include 1 ToyJaxBook.Translations.Preface}')
    part_before = {1: 1, 6: 2, 8: 3}
    max_ch = max(available, default=CHAPTERS[-1] if (part_intros or glossary) else CHAPTERS[0])
    for n in CHAPTERS:
        pno = part_before.get(n)
        if pno in part_intros:
            slots.append(f'{{include 1 ToyJaxBook.Translations.Part{pno}Intro}}')
        if n <= max_ch:
            if n in available:
                slots.append(f'{{include 1 ToyJaxBook.Translations.Ch{n:02}}}')
            else:
                slots.append(f'# {n}장' + (unnumbered if n == 0 else ''))
    if glossary:
        slots.append('{include 1 ToyJaxBook.Translations.Glossary}')

    driver = work / 'KoreanEdition.lean'
    driver.write_text('\n'.join('import ' + name for name in ['VersoManual', *modules]) +
                      f'\nopen Verso Verso.Genre Verso.Genre.Manual\n#doc (Manual) "{KOREAN_TITLE}" =>\n\n' +
                      '\n\n'.join(slots) + '\n')
    subprocess.run(['lake', 'env', 'lean', '--root=' + str(work), '-o',
                    str(work / 'KoreanEdition.olean'), str(driver)], cwd=ROOT, check=True)
    main = work / 'RenderKorean.lean'
    main.write_text('import KoreanEdition\nopen Verso Verso.Genre Verso.Genre.Manual\n'
                    'def main := manualMain (%doc KoreanEdition) '
                    '(config := { htmlDepth := 1, emitHtmlMulti := .immediately })\n')
    search = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=ROOT, text=True).strip()
    subprocess.run(['lake', 'env', 'env', f'LEAN_PATH={work}:{search}', 'lean',
                    f'--load-dynlib={md4lean_library()}', '--run', str(main),
                    '--output', str(work / 'translated')], cwd=ROOT, check=True)
    return work / 'translated' / 'html-multi'


def search_rows(page, label, path):
    rows = []
    for block in BLOCK.finditer(page):
        anchor = re.search(r'\bid="([^"]+)"', block['attrs'])
        if anchor:
            snippet = passage_text(block['body'])
            if snippet:
                rows.append([label, f'{path}#{anchor[1]}', snippet])
    return rows


def publish(site, work):
    """Write ko/ into the English site: chapters, part intros, glossary, waiting pages, home, search data and terms."""
    status = states()
    available = {n for n in status if status[n] == 'current'}
    for n in sorted(available):
        verify(n)
    preface_state = pair_state(*preface_paths())
    if preface_state == 'current':
        verify_preface()

    part_states = {}
    current_parts = set()
    for part_no, slug, *_ in PART_INTROS:
        st = pair_state(*part_paths(part_no))
        part_states[part_no] = st
        if st == 'current':
            verify_part(part_no)
            current_parts.add(part_no)

    glossary_state = pair_state(*glossary_paths())
    glossary_current = glossary_state == 'current'
    if glossary_current:
        verify_glossary()

    published = (
        available
        | ({PREFACE} if preface_state == 'current' else set())
        | {f'part-{p}' for p in current_parts}
        | ({'glossary'} if glossary_current else set())
    )
    rendered = render_translations(
        work, available, PREFACE in published, part_intros=current_parts, glossary=glossary_current
    )

    chapters = {}
    rows = {}
    names = {}

    for n, current in status.items():
        slug = f'chapter-{n:02}'
        path = site / slug / 'index.html'
        english = path.read_text()
        en_source, ko_source = chapter_paths(n)
        name = bare_title(DOC_TITLE.search(en_source.read_text())[1])
        dest = site / 'ko' / slug / 'index.html'
        dest.parent.mkdir(parents=True, exist_ok=True)
        if n in available:
            raw = (rendered / slug / 'index.html').read_text()
            korean = localized_page(english, raw, n, published)
            chapters[n] = (dest, edition_link(korean, chapter_link(n), 'English', 'en'))
            path.write_text(edition_link(english, f'ko/{chapter_link(n)}', '한국어', 'ko'))
            name = bare_title(DOC_TITLE.search(ko_source.read_text())[1])
            target, language, suffix = f'ko/{chapter_link(n)}', 'ko', ''
        else:
            dest.write_text(waiting_page(slug, current))
            label = '원문 변경 · 번역 갱신 대기' if current == 'stale' else '번역 대기'
            target, language, suffix = chapter_link(n), 'en', f' · {label}'
            path.write_text(edition_link(english, f'ko/{chapter_link(n)}', f'한국어 · {label}', 'ko'))
        names[n] = name
        rows[n] = (f'<a href="{target}"><span class="meeting-no">{n}장</span> · '
                   f'<span lang="{language}">{escape(name)}</span></a>{suffix}')

    for part_no, slug, *_ in PART_INTROS:
        rel = chapter_link(slug)
        path = site / rel
        english = path.read_text()
        en_source, ko_source = part_paths(part_no)
        en_name = bare_title(DOC_TITLE.search(en_source.read_text())[1])
        dest = site / 'ko' / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        st = part_states[part_no]
        if part_no in current_parts:
            raw = (rendered / rel).read_text()
            korean = localized_page(english, raw, slug, published)
            chapters[slug] = (dest, edition_link(korean, rel, 'English', 'en'))
            path.write_text(edition_link(english, f'ko/{rel}', '한국어', 'ko'))
            name = bare_title(DOC_TITLE.search(ko_source.read_text())[1])
            rows[slug] = (f'<a href="ko/{rel}"><span class="meeting-no">도입</span> · '
                          f'<span lang="ko">{escape(name)}</span></a>')
        else:
            dest.write_text(waiting_page(slug, st, '부 도입'))
            label = '원문 변경 · 번역 갱신 대기' if st == 'stale' else '번역 대기'
            path.write_text(edition_link(english, f'ko/{rel}', f'한국어 · {label}', 'ko'))
            name = en_name
            rows[slug] = (f'<a href="{rel}"><span class="meeting-no">도입</span> · '
                          f'<span lang="en">{escape(name)}</span></a> · {label}')
        names[slug] = name

    slug = chapter_link(PREFACE)
    english = (site / slug).read_text()
    if PREFACE in published:
        korean = localized_page(english, (rendered / slug).read_text(), PREFACE, published)
        chapters[PREFACE] = (site / 'ko' / slug, edition_link(korean, slug, 'English', 'en'))
        (site / slug).write_text(edition_link(english, f'ko/{slug}', '한국어', 'ko'))
        names[PREFACE] = preface_name()
        rows[PREFACE] = f'<a href="ko/{slug}"><span lang="ko">{escape(names[PREFACE])}</span></a>'
    else:
        (site / 'ko' / slug).parent.mkdir(parents=True, exist_ok=True)
        (site / 'ko' / slug).write_text(waiting_page(PREFACE, preface_state, '서문'))
        label = '원문 변경 · 번역 갱신 대기' if preface_state == 'stale' else '번역 대기'
        (site / slug).write_text(edition_link(english, f'ko/{slug}', f'한국어 · {label}', 'ko'))
        names[PREFACE] = bare_title(preface_title())
        rows[PREFACE] = (f'<a href="{slug}"><span lang="en">{escape(names[PREFACE])}</span></a> · {label}')

    # Render bilingual glossary page and language switch.
    glossary_en_path = site / 'glossary' / 'index.html'
    glossary_ko_dest = site / 'ko' / 'glossary' / 'index.html'
    if glossary_en_path.is_file():
        glossary_en_html = glossary_en_path.read_text()
        glossary_ko_dest.parent.mkdir(parents=True, exist_ok=True)
        if glossary_current:
            raw_glossary = (rendered / 'glossary' / 'index.html').read_text()
            ko_glossary = localized_page(glossary_en_html, raw_glossary, 'glossary', published)
            nav_ko_glossary = course_nav(list(units()), names, None, True, reference='glossary',
                                         korean_rows=rows, glossary_ko=True)
            ko_glossary = re.sub(r'<div class="course-toc">.*?</div>', lambda _: nav_ko_glossary,
                                 ko_glossary, count=1, flags=re.S)
            ko_glossary = re.sub(r'<nav class="prev-next-buttons">.*?</nav>', '', ko_glossary, flags=re.S)
            glossary_ko_dest.write_text(edition_link(ko_glossary, 'glossary/index.html', 'English', 'en'))
            glossary_en_html = re.sub(r'<nav class="prev-next-buttons">.*?</nav>', '', glossary_en_html, flags=re.S)
            glossary_en_path.write_text(edition_link(glossary_en_html, 'ko/glossary/index.html', '한국어', 'ko'))
        else:
            glossary_ko_dest.write_text(waiting_page('glossary', glossary_state, '용어집'))
            label = '원문 변경 · 번역 갱신 대기' if glossary_state == 'stale' else '번역 대기'
            glossary_en_html = re.sub(r'<nav class="prev-next-buttons">.*?</nav>', '', glossary_en_html, flags=re.S)
            glossary_en_path.write_text(edition_link(glossary_en_html, 'ko/glossary/index.html', f'한국어 · {label}', 'ko'))

    search = []
    for n, (dest, page) in chapters.items():
        dest.parent.mkdir(parents=True, exist_ok=True)
        nav = course_nav(list(units()), names, n, True, korean_rows=rows, glossary_ko=glossary_current)
        page = re.sub(r'<div class="course-toc">.*?</div>', lambda _: nav, page, count=1, flags=re.S)
        page = reader_buttons(page, n, reading_order(), names, translated=published)
        dest.write_text(page)
        heading = names[n] if (n == PREFACE or is_part_intro(n)) else f'{n}장 · {names[n]}'
        search += search_rows(page, heading, f'ko/{chapter_link(n)}')

    out = site / 'ko'
    (out / 'terms.json').write_text(json.dumps(list(terms().values()), indent=2, ensure_ascii=False) + '\n')
    home = site / 'index.html'
    english = home.read_text()
    index_page = localized_home(english, {n: v for n, v in names.items() if n != PREFACE}, rows,
                                published, glossary_ko=glossary_current)
    search += [row for row in search_rows(index_page, '서문', 'ko/index.html') if '#preface-' in row[1]]
    (out / 'search-passages.json').write_text(json.dumps(search, ensure_ascii=False))
    (out / 'index.html').write_text(edition_link(index_page, 'index.html', 'English', 'en'))
    home.write_text(edition_link(english, 'ko/index.html', '한국어', 'ko'))
    return {
        'available': available,
        'published': published,
        'glossary_ko': glossary_current,
        'names': names,
        'rows': rows,
        'states': status,
    }
