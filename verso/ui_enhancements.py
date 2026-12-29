"""Build reader indexes only after bilingual passage IDs and Lean anchors are final."""
import json
import re
from html import unescape
from pathlib import Path

from editions import chapter_slug, reading_order
from polish import ALIAS_SPAN, STATEMENT_HEAD
from term_popovers import plain_text

SCRIPT = '<script defer="defer" src="static/ui-next.js"></script>'
BLOCK = re.compile(r'<(h[123]|p)\b[^>]*?\bid="([^"]+)"([^>]*)>(.*?)</\1>', re.DOTALL)
MATH = re.compile(r'<code class="math (?:inline|display)">(.*?)</code>', re.DOTALL)
CONTINUATION = re.compile(
    r'\s*(?:<(?:ol|ul)\b[^>]*>\s*<li>\s*<p\b[^>]*>(.*?)</p>|'
    r'<p\b[^>]*>\s*' + ALIAS_SPAN + r'(<code class="math display">.*?</code>)\s*</p>)', re.DOTALL,
)


def excerpt(fragment):
    text = plain_text(MATH.sub(r'$\1$', fragment)).replace("🔗", "")
    text = " ".join(text.split())
    if len(text) <= 380:
        return text
    stop = text.find(" ", 360)
    if text[:stop].count("$") % 2:
        stop = text.find("$", stop) + 1
    return text[:stop] + "…" if 0 < stop < len(text) else text


def index_unit(page, path, lang, commands, refs):
    if "<main" not in page:
        return
    main = page.partition("<main>")[2].partition('<aside class="reader-feedback')[0].partition("</main>")[0]
    solutions = main.partition('data-kind="solutions"')[0]
    section = ""
    for block in BLOCK.finditer(main):
        tag, anchor, attrs, body = block.groups()
        href = f"{path}#{anchor}"
        if tag != "p":
            section = anchor
            row = commands.setdefault(href, {"href": href, "kind": "section"})
            row[lang] = excerpt(body)
            continue
        if block.start() >= len(solutions) or (lang == "ko" and href not in commands):
            continue
        label = STATEMENT_HEAD.match(body)
        if "data-passage" not in attrs or not label:
            continue
        head, _, statement = body.partition("</strong>")
        title = excerpt(head)
        continuation = CONTINUATION.match(main, block.end())
        if continuation:
            statement += " " + (continuation[1] or continuation[2])
        row = commands.setdefault(href, {"href": href, "kind": "result", "number": label["num"]})
        row[lang] = title
        key = ("ko/" if lang == "ko" else "") + href
        refs[key] = {'title': title, 'number': label["num"], 'section': section, 'summary': excerpt(statement)}


def enhance_reader(stage: Path):
    static = stage / "static"
    commands: dict[str, dict[str, str]] = {}
    refs: dict[str, dict[str, str]] = {}
    order = reading_order()
    for lang, prefix in (("en", ""), ("ko", "ko/")):
        for unit in order:
            path = f"{chapter_slug(unit)}/index.html"
            page = stage / prefix / path
            if page.is_file():
                index_unit(page.read_text(), path, lang, commands, refs)

    glossary_index_path = static / "glossary-index.json"
    if glossary_index_path.is_file():
        terms = json.loads(glossary_index_path.read_text())["terms"]
        for term in terms.values():
            href = term["glossary_href"]
            commands[href] = {'kind': "term", 'href': href, 'en': term["en"], 'ko': term["ko"]}

    for source in sorted((stage / "lean").glob("*.html")):
        if source.name == "index.html":
            continue
        for name in re.findall(r'<span id="([^"]+)">', source.read_text()):
            name = unescape(name)
            href = f"lean/{source.name}#{name}"
            commands[href] = {'kind': "lean", 'href': href, 'en': name, 'ko': name}

    for name, data in (("xref", refs), ("command", list(commands.values()))):
        (static / f"{name}-index.json").write_text(
            json.dumps(data, ensure_ascii=False, separators=(",", ":")) + "\n"
        )
    for page in stage.rglob("index.html"):
        html = page.read_text()
        if 'src="static/reader.js"' in html and SCRIPT not in html:
            page.write_text(html.replace("</head>", SCRIPT + "</head>", 1))
