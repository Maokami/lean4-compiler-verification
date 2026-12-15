"""Render synchronized Korean chapters with the same passage addresses as the English edition."""
from html import escape
import json
import re
import subprocess

from editions import (KOREAN_TITLE, TITLE, chapter_link, course_nav, home_start, insert_home_start,
                      playground_home, reader_buttons, units)
from passages import passage_text
from translation import CHAPTERS, KOREAN, ROOT, chapter_paths, states, terms, verify

BLOCK = re.compile(r'<(?P<tag>p|pre)\b(?P<attrs>[^>]*)>(?P<body>.*?)</(?P=tag)>', re.S)
HEADING = re.compile(r'<h[123](?: id="[^"]*")?>\s*(.*?)<span class="permalink-widget', re.S)
DOC_TITLE = re.compile(r'#doc \(Manual\) "([^"]+)"')
# Section tags of this book: chapter sections, exercises and their solutions.
SECTION_TAG = re.compile(r'ch(\d\d)(?:-[\w-]+)?|(?:sol-)?C(\d\d)-[A-Z]+')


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
    """Point chapter links at the Korean edition when that chapter is published in Korean."""
    def chapter(match):
        return f'href="ko/chapter-{match[1]}/' if int(match[1]) in available else match[0]
    page = re.sub(r'href="chapter-(\d\d)/', chapter, page)
    return page.replace('href="practice/index.html"', 'href="ko/practice/index.html"')


def localized_page(en, ko, number, available):
    """Put the Korean manuscript into the English page frame, keeping the English passage IDs."""
    start, end = manuscript(en)
    left, right = manuscript(ko)
    original, translated = en[start:end], ko[left:right]
    english_blocks = list(BLOCK.finditer(original))
    if len(english_blocks) != len(list(BLOCK.finditer(translated))):
        raise ValueError(f'Chapter {number}: paragraph alignment failed')
    blocks = iter(english_blocks)

    def align(match):
        reference = next(blocks)
        if reference['tag'] != match['tag']:
            raise ValueError(f'Chapter {number}: mismatched paragraph kind')
        return f'<{match["tag"]}{reference["attrs"]}>{match["body"]}</{match["tag"]}>'

    translated = BLOCK.sub(align, translated)
    if not re.search(r'<h1 id=', translated):
        translated = translated.replace('<h1>', f'<h1 id="ch{number:02}">', 1)
    shell = en[:start] + '⟪chapter⟫' + en[end:]
    eng_heads, ko_heads = HEADING.findall(original), HEADING.findall(translated)
    if len(eng_heads) != len(ko_heads):
        raise ValueError(f'Chapter {number}: heading alignment failed')
    for old, new in zip(eng_heads, ko_heads):
        # Verso's sidebar and page title omit the section number.
        a, b = [re.sub(r'^\d+(?:\.\d+)*\.\s*', '', s.strip()) for s in (old, new)]
        shell = shell.replace('>' + a + '<', '>' + b + '<')
    page = shell.replace('⟪chapter⟫', translated)
    page = korean_shell(page, './../', '../../')

    def permalink(match):
        found = SECTION_TAG.fullmatch(match[1])
        if not found:
            return match[0]
        return f'href="chapter-{found[1] or found[2]}/#{match[1]}"'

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


def waiting_page(slug, status):
    """A Korean placeholder that sends the reader to the same place in the English chapter."""
    title = '번역 갱신 대기' if status == 'stale' else '번역 대기'
    reason = ('원문 또는 용어가 바뀌어 이 장의 번역을 다시 대조하고 있습니다.' if status == 'stale'
              else '이 장은 아직 한국어로 옮기지 않았습니다.')
    return ('<!doctype html><html lang="ko"><meta charset="utf-8">'
            '<meta name="viewport" content="width=device-width, initial-scale=1">'
            f'<title>{title}</title><h1>{title}</h1><p>{reason}</p>'
            f'<a id="original" href="../../{slug}/index.html">같은 위치의 영어 원문</a> · '
            '<a href="../index.html">한국어판 목차</a>'
            '<script>document.querySelector("#original").hash=location.hash;</script></html>')


def preface_html():
    """The reviewed Korean preface with numbered paragraph IDs for search results."""
    preface = (KOREAN / 'home.html').read_text()
    paragraphs = iter(range(1, len(re.findall(r'<p>', preface)) + 1))
    return re.sub(r'<p>', lambda _: f'<p id="preface-{next(paragraphs)}">', preface)


def localized_home(english, names, rows, available):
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
    # The home contents name no translation status: a waiting chapter is just a link to English.
    home_rows = {n: row.split('</a>', 1)[0] + ' <small lang="ko">(영어 원문)</small></a>' if '</a> · ' in row else row
                 for n, row in rows.items()}
    page = re.sub(r'<div class="course-toc">.*?</div>',
                  lambda match: course_nav(groups, names, None, '<details' in match[0],
                                           korean_rows=rows if '<details' in match[0] else home_rows),
                  page, flags=re.S)
    page = page.replace('<h2>차례</h2>', '<section id="book-search" hidden></section>'
                        '<script defer src="static/korean-search.js"></script><h2>차례</h2>', 1)
    return reader_buttons(page, None, list(CHAPTERS), names, translated=available)


def md4lean_library():
    """The shared library that lets the Lean interpreter call Verso's Markdown parser."""
    subprocess.run(['lake', 'build', 'MD4Lean:shared'], cwd=ROOT, check=True)
    return subprocess.check_output(['lake', 'query', 'MD4Lean:shared'], cwd=ROOT, text=True).strip().splitlines()[-1]


def render_translations(work, available):
    """Render the current Korean chapters with a generated root document.

    Lean 4.36 cannot run Verso with ``lean --run`` alone because the interpreter
    does not find MD4Lean's native symbols, so the driver loads MD4Lean's shared
    library explicitly.
    """
    modules = [f'ToyJaxBook.Translations.Ch{n:02}' for n in sorted(available)]
    subprocess.run(['lake', 'build', *modules], cwd=ROOT, check=True)
    # Keep the chapter numbering when an earlier translation is not current.
    slots = [f'{{include 1 ToyJaxBook.Translations.Ch{n:02}}}' if n in available else f'# {n}장'
             for n in range(1, max(available) + 1)]
    driver = work / 'KoreanEdition.lean'
    driver.write_text('\n'.join('import ' + name for name in modules) +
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
    """Write ko/ into the English site: chapters, waiting pages, home, search data and terms."""
    status = states()
    available = {n for n in status if status[n] == 'current'}
    for n in sorted(available):
        verify(n)
    rendered = render_translations(work, available) if available else None
    chapters = {}
    rows = {}
    names = {}
    for n, current in status.items():
        slug = f'chapter-{n:02}'
        path = site / slug / 'index.html'
        english = path.read_text()
        en_source, ko_source = chapter_paths(n)
        name = DOC_TITLE.search(en_source.read_text())[1]
        dest = site / 'ko' / slug / 'index.html'
        dest.parent.mkdir(parents=True, exist_ok=True)
        if n in available:
            raw = (rendered / slug / 'index.html').read_text()
            korean = localized_page(english, raw, n, available)
            chapters[n] = (dest, edition_link(korean, chapter_link(n), 'English', 'en'))
            path.write_text(edition_link(english, f'ko/{chapter_link(n)}', '한국어', 'ko'))
            name = DOC_TITLE.search(ko_source.read_text())[1]
            target, language, suffix = f'ko/{chapter_link(n)}', 'ko', ''
        else:
            dest.write_text(waiting_page(slug, current))
            label = '원문 변경 · 번역 갱신 대기' if current == 'stale' else '번역 대기'
            target, language, suffix = chapter_link(n), 'en', f' · {label}'
            # The waiting page keeps the reader's fragment and links back to the same place.
            path.write_text(edition_link(english, f'ko/{chapter_link(n)}', f'한국어 · {label}', 'ko'))
        names[n] = name
        rows[n] = (f'<a href="{target}"><span class="meeting-no">{n}장</span> · '
                   f'<span lang="{language}">{escape(name)}</span></a>{suffix}')
    search = []
    for n, (dest, page) in chapters.items():
        nav = course_nav(list(units()), names, n, True, korean_rows=rows)
        page = re.sub(r'<div class="course-toc">.*?</div>', lambda _: nav, page, count=1, flags=re.S)
        page = reader_buttons(page, n, list(CHAPTERS), names, translated=available)
        dest.write_text(page)
        search += search_rows(page, f'{n}장 · {names[n]}', f'ko/{chapter_link(n)}')
    out = site / 'ko'
    (out / 'terms.json').write_text(json.dumps(list(terms().values()), indent=2, ensure_ascii=False) + '\n')
    home = site / 'index.html'
    english = home.read_text()
    index_page = localized_home(english, names, rows, available)
    search += [row for row in search_rows(index_page, '서문', 'ko/index.html') if '#preface-' in row[1]]
    (out / 'search-passages.json').write_text(json.dumps(search, ensure_ascii=False))
    (out / 'index.html').write_text(edition_link(index_page, 'index.html', 'English', 'en'))
    home.write_text(edition_link(english, 'ko/index.html', '한국어', 'ko'))
    return {'available': available, 'names': names, 'rows': rows, 'states': status}
