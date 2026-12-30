"""Post-process rendered textbook HTML for academic layout and mobile polish."""
import re

ENABLE_LEAN = True
MANUSCRIPT_FORMAT = "verso-lean"

ALIAS_SPAN = r'(?:<span\s+id="[^"]+"\s+data-current-passage="[^"]+"></span>\s*)*'

STATEMENT_HEAD = re.compile(
    r'^\s*' + ALIAS_SPAN + r'<strong>\s*(?:'
    r'(?P<theorem>Theorem|Lemma|Proposition|Corollary|정리|보조정리|명제|따름정리)'
    r'|(?P<definition>Definition|정의)'
    r'|(?P<example>Example|예|예제)'
    r')\s+(?P<num>(?:[A-Z]\.)?\d+(?:\.\d+)+)\s*(?:\.\s*</strong>|</strong>\s*\(|\()',
    re.S,
)

PURE_DISPLAY_MATH_P = re.compile(
    r'^\s*' + ALIAS_SPAN + r'(?:'
    r'<(?:code|span)\b[^>]*\bclass="[^"]*\bmath\s+display\b[^"]*"[^>]*>.*?</(?:code|span)>'
    r'|<math\b[^>]*\bdisplay="block"[^>]*>.*?</math>'
    r')\s*$',
    re.S,
)

LEAN_META_P = re.compile(
    r'(<p\b(?P<attrs>[^>]*)>)(?P<body>\s*' + ALIAS_SPAN +
    r'<strong>\s*Lean 4(?:\s+(?:verification|검증):?)?\s*</strong>.*?)</p>',
    re.S,
)

LEAN_DISCLOSURE = re.compile(
    r'<details class="reading-detail">(<summary>\s*Lean 4(?:\s+(?:formalization|형식화)\b|\s*·))',
)

REDUNDANT_LEAN_LABEL = re.compile(
    r'\(\s*(?:Checked in Lean|Lean으로 검사됨)\s*\)',
)

LEGACY_GUIDE_LABEL = re.compile(
    r'^\s*' + ALIAS_SPAN + r'<strong>\s*(?:'
    r'Map position|Where we are|In this chapter|Prerequisites|Next|Limit of [^<.]{1,40}|'
    r'지도 위치|지금 여기|이 장에서|선수 지식|이어지는 내용|[^<.]{1,24}의 한계'
    r')\.',
    re.S,
)


def _add_class(attrs: str, cls: str) -> str:
    m = re.search(r'\bclass="([^"]*)"', attrs)
    if m:
        classes = m.group(1).split()
        if cls in classes:
            return attrs
        return attrs[:m.start(1)] + m.group(1) + ' ' + cls + attrs[m.end(1):]
    return attrs + f' class="{cls}"'


def _find_matching_close(html: str, tag: str, open_end: int) -> int:
    """Return index immediately after the matching </tag> starting from open_end."""
    token = re.compile(rf'<(/?){tag}\b[^>]*>', re.I)
    depth = 1
    for m in token.finditer(html, open_end):
        if m.group(1):
            depth -= 1
            if depth == 0:
                return m.end()
        else:
            depth += 1
    return -1


def wrap_tables(html: str) -> str:
    """Wrap tabular tables in a horizontal-scroll container for mobile."""
    pattern = re.compile(r'<table\b[^>]*\bclass="[^"]*\btabular\b[^"]*"[^>]*>', re.I)
    out = []
    pos = 0
    for m in pattern.finditer(html):
        if m.start() < pos:
            continue
        prefix = html[max(0, m.start() - 40):m.start()]
        if 'class="table-scroll"' in prefix:
            continue
        end = _find_matching_close(html, 'table', m.end())
        if end < 0:
            continue
        out.append(html[pos:m.start()])
        out.append('<div class="table-scroll">')
        out.append(html[m.start():end])
        out.append('</div>')
        pos = end
    out.append(html[pos:])
    return ''.join(out)


def mark_lean_meta(html: str) -> str:
    """Tag chapter-top Lean 4 metadata paragraphs with class="lean-meta"."""
    def repl(m):
        attrs = _add_class(m.group('attrs'), 'lean-meta')
        return f'<p{attrs}>{m.group("body")}</p>'

    if '<main>' not in html or '</main>' not in html:
        return html
    start = html.index('<main>')
    end = html.index('</main>', start)
    body = LEAN_META_P.sub(repl, html[start:end], count=1)
    return html[:start] + body + html[end:]


def classify_reading_details(html: str) -> str:
    """Mark Lean 4 formalization disclosure cards separately from general notes."""
    return LEAN_DISCLOSURE.sub(
        r'<details class="reading-detail" data-detail-kind="lean">\1',
        html,
    )


def check_redundant_lean_labels(html: str) -> list[str]:
    """Return redundant inline '(Checked in Lean)' / '(Lean으로 검사됨)' labels in <main>."""
    if '<main>' in html and '</main>' in html:
        start = html.index('<main>')
        end = html.index('</main>', start)
        region = html[start:end]
    else:
        region = html
    return [m.group(0) for m in REDUNDANT_LEAN_LABEL.finditer(region)]


def _extract_only_paragraphs(inner: str) -> list[str] | None:
    """Return all <p>...</p> elements if inner consists solely of paragraphs and whitespace."""
    paras = []
    pos = 0
    while pos < len(inner):
        ws = re.match(r'\s*', inner[pos:])
        pos += ws.end()
        if pos >= len(inner):
            break
        pm = re.match(r'<p\b[^>]*>', inner[pos:], re.I)
        if not pm:
            return None
        p_end = _find_matching_close(inner, 'p', pos + pm.end())
        if p_end < 0:
            return None
        paras.append(inner[pos:p_end])
        pos = p_end
    return paras or None


def normalize_legacy_chapter_guide(html: str) -> str:
    """Collapse confirmed chapter-top guide blockquotes into <aside class="chapter-guide">."""
    if re.search(r'<aside\b[^>]*\bclass="[^"]*\bchapter-guide\b', html):
        return html
    anchor_end = -1
    if '<nav class="edition-switch"' in html:
        nav_start = html.index('<nav class="edition-switch"')
        nav_close = html.find('</nav>', nav_start)
        if nav_close != -1:
            anchor_end = nav_close + len('</nav>')
    elif '<main>' in html:
        main_start = html.index('<main>')
        h1_match = re.search(r'</h1>', html[main_start:])
        if h1_match:
            anchor_end = main_start + h1_match.end()
    if anchor_end < 0:
        return html

    leading_ws = re.match(r'\s*', html[anchor_end:]).group(0)
    cursor = anchor_end + len(leading_ws)
    guide_chunks = []
    aside_id = None
    consumed_end = cursor

    while cursor < len(html):
        ws = re.match(r'\s*', html[cursor:])
        bq_start = cursor + ws.end()
        bm = re.match(r'<blockquote\b([^>]*)>', html[bq_start:], re.I)
        if not bm:
            break
        bq_end = _find_matching_close(html, 'blockquote', bq_start + bm.end())
        if bq_end < 0:
            break
        inner = html[bq_start + bm.end():bq_end - len('</blockquote>')]
        paras = _extract_only_paragraphs(inner)
        if not paras:
            break
        first_body = re.sub(r'^<p\b[^>]*>|</p>$', '', paras[0], flags=re.S)
        if not LEGACY_GUIDE_LABEL.match(first_body):
            break
        id_match = re.search(r'\bid="([^"]+)"', bm.group(1))
        if id_match:
            bq_id = id_match.group(1)
            if aside_id is None:
                aside_id = bq_id
            else:
                guide_chunks.append(f'<span id="{bq_id}"></span>')
        guide_chunks.extend(paras)
        consumed_end = bq_end
        cursor = bq_end

    if not guide_chunks:
        return html
    id_attr = f' id="{aside_id}"' if aside_id is not None else ''
    guide = f'<aside{id_attr} class="chapter-guide">' + ''.join(guide_chunks) + '</aside>'
    return html[:anchor_end] + leading_ws + guide + html[consumed_end:]


def _consume_statement_continuations(body: str, pos: int) -> int:
    """Advance pos past immediate display-math paragraphs and a single following list."""
    cursor = pos
    while True:
        ws = re.match(r'\s*', body[cursor:])
        nxt = cursor + ws.end()
        pm = re.match(r'<p\b[^>]*>', body[nxt:])
        if not pm:
            break
        p_end = _find_matching_close(body, 'p', nxt + pm.end())
        if p_end < 0:
            break
        inner = body[nxt + pm.end():p_end - 4]
        if PURE_DISPLAY_MATH_P.match(inner):
            cursor = p_end
        else:
            break

    ws = re.match(r'\s*', body[cursor:])
    nxt = cursor + ws.end()
    lm = re.match(r'<(ol|ul)\b[^>]*>', body[nxt:])
    if lm:
        l_end = _find_matching_close(body, lm.group(1), nxt + lm.end())
        if l_end >= 0:
            cursor = l_end

    return cursor


def group_math_statements(html: str) -> str:
    """Wrap body Definition / Theorem / Lemma / Corollary / Example blocks cleanly."""
    if '<main>' not in html or '</main>' not in html:
        return html
    main_start = html.index('<main>')
    main_end = html.index('</main>', main_start)
    body = html[main_start:main_end]

    cutoff = len(body)
    for marker in ('<details class="chapter-appendix"', '<aside class="study"'):
        idx = body.find(marker)
        if idx != -1 and idx < cutoff:
            cutoff = idx

    region = body[:cutoff]
    out = []
    pos = 0
    skip_tags = {'details', 'ul', 'ol', 'li', 'table', 'blockquote', 'aside'}
    skip_depth = 0
    math_block_depth = 0
    seen_statements = set()

    tag_re = re.compile(r'<(/?)([a-zA-Z0-9]+)\b([^>]*)>')
    cursor = 0
    while cursor < len(region):
        m = tag_re.search(region, cursor)
        if not m:
            break
        closing, tag_raw, attrs = m.group(1), m.group(2).lower(), m.group(3)
        self_closing = attrs.rstrip().endswith('/')

        if tag_raw == 'div':
            if not closing and not self_closing and 'math-block' in attrs:
                math_block_depth += 1
            elif closing and math_block_depth > 0:
                math_block_depth -= 1
            cursor = m.end()
            continue

        if tag_raw in skip_tags:
            if not closing and not self_closing:
                skip_depth += 1
            elif closing and skip_depth > 0:
                skip_depth -= 1
            cursor = m.end()
            continue

        if tag_raw == 'p' and not closing and skip_depth == 0:
            p_end = _find_matching_close(region, 'p', m.end())
            if p_end < 0:
                cursor = m.end()
                continue
            inner = region[m.end():p_end - 4]
            sm = STATEMENT_HEAD.match(inner)
            if sm:
                kind = (
                    'theorem' if sm.group('theorem')
                    else 'definition' if sm.group('definition')
                    else 'example'
                )
                stmt_key = (kind, sm.group('num'))
                if math_block_depth > 0:
                    seen_statements.add(stmt_key)
                    cursor = p_end
                    continue
                if stmt_key in seen_statements:
                    cursor = p_end
                    continue
                seen_statements.add(stmt_key)
                block_end = _consume_statement_continuations(region, p_end)
                out.append(region[pos:m.start()])
                out.append(f'<div class="math-block math-block--{kind}">')
                out.append(region[m.start():block_end])
                out.append('</div>')
                pos = block_end
                cursor = block_end
                continue
            cursor = p_end
            continue

        cursor = m.end()

    out.append(region[pos:])
    return html[:main_start] + ''.join(out) + body[cutoff:] + html[main_end:]


def polish_page(html: str, is_chapter: bool = False, enable_lean: bool = ENABLE_LEAN) -> str:
    """Apply layout and semantic HTML polish to a rendered textbook page."""
    html = wrap_tables(html)
    if is_chapter:
        html = normalize_legacy_chapter_guide(html)
        if enable_lean:
            html = mark_lean_meta(html)
            html = classify_reading_details(html)
        html = group_math_statements(html)
    return html



def chapter_numbers(book):
    """Enumerate chapter numbers through chapter_count, with optional chapter 0."""
    return range(0 if book.get("chapter_zero") else 1, book["chapter_count"] + 1)


def appendix_slugs(book):
    """Enumerate configured appendix slugs (e.g. appendix-a1 .. appendix-a7)."""
    count = book.get("appendix_count", 0)
    prefix = str(book.get("appendix_prefix", "a")).lower()
    return [f"appendix-{prefix}{i}" for i in range(1, count + 1)]


def check_chapter_zero(site, book):
    """Check the chapter 0 output after both editions have been rendered."""
    if not book.get("chapter_zero"):
        return
    from html import unescape
    from pathlib import Path

    canonical_ko = book.get("canonical_language", "en") == "ko"
    editions = (("", r"0장(?:\s+|$)"), ("en/", r"0\.\s+")) if canonical_ko else (("", r"0\.\s+"), ("ko/", r"0장(?:\s+|$)"))
    for edition, prefix in editions:
        page = Path(site) / edition / "chapter-00/index.html"
        if not page.is_file():
            raise ValueError(f"Chapter 0 page missing: {page}")
        main = re.search(r"<main\b[^>]*>(.*?)</main>", page.read_text(encoding="utf-8"), re.S)
        heading = re.search(r"<h1\b[^>]*>(.*?)</h1>", main[1], re.S) if main else None
        title = unescape(re.sub(r"<[^>]*>", "", heading[1])).strip() if heading else ""
        if not re.match(prefix, title):
            raise ValueError(f"Chapter 0 heading must start with its manual number: {page}")


def add_reader_actions(html, *, session, revision, chapter_url, language):
    """Add public issue links to a rendered chapter inside the chapter column, before its closing pager."""
    from html import escape
    from urllib.parse import urlencode

    if 'id="textbook-feedback"' in html or "</main>" not in html:
        return html
    korean = language == "ko"
    heading = "질문과 의견" if korean else "Questions and feedback"
    license_notice = (
        "기여를 제출하면 본문 CC BY 4.0, 코드 Apache-2.0으로 쓰이는 데 동의한 것으로 봅니다."
        if korean else
        "By submitting a contribution, you agree to its use under CC BY 4.0 for textbook "
        "content and Apache-2.0 for code."
    )
    actions = []
    for kind, label, prompt in (
        ("question", "질문 남기기" if korean else "Ask a question",
         "무엇이 궁금한가요?" if korean else "What would you like to ask?"),
        ("correction", "정정 제안" if korean else "Suggest a correction",
         "현재 문구와 제안하는 수정:" if korean else "Current wording and suggested change:"),
    ):
        query = urlencode({
            "template": f"{kind}.md",
            "title": f"[{session}] ",
            "body": (
                f"{prompt}\n\n{chapter_url}\n\nSession: {session}\n\n"
                f"Edition: {language}\n\nRevision: {revision}\n\nKind: {kind}\n\n"
                f"{license_notice}"
            ),
        })
        href = escape(f"https://github.com/Maokami/lean4-compiler-verification/issues/new?{query}", quote=True)
        actions.append(f'<a data-feedback-kind="{kind}" href="{href}">{label}</a>')
    panel = (
        '<aside class="study" id="textbook-feedback" aria-labelledby="textbook-feedback-title">'
        f'<h2 id="textbook-feedback-title">{heading}</h2>'
        f'<div class="study-actions">{"".join(actions)}</div></aside>'
    )
    main_end = html.index("</main>")
    wrapper = re.search(r'<div\b[^>]*\bclass="content-wrapper"[^>]*>', html[:main_end])
    if wrapper:
        wrapper_end = _find_matching_close(html, "div", wrapper.end())
        if wrapper.end() <= wrapper_end <= main_end:
            main_end = html.rindex("</div", wrapper.end(), wrapper_end)
            pagers = list(re.finditer(
                r'<nav\b[^>]*\bclass="prev-next-buttons(?: [^"]*)?"[^>]*>',
                html[wrapper.end():main_end],
            ))
            if pagers:
                main_end = wrapper.end() + pagers[-1].start()
    return html[:main_end] + panel + html[main_end:]


MOVED_ANCHOR_UNIT_RE = re.compile(
    r"(?:chapter-[0-9]{2,3}|appendix-[a-z0-9][a-z0-9_-]*|part-[a-z0-9][a-z0-9_-]*|"
    r"workbook-[a-z0-9][a-z0-9_-]*|preface|practice)"
)
EXTRA_UNIT_GLOBS = []
CANONICAL_LANGUAGE = "en"


def _is_valid_moved_unit(unit: str) -> bool:
    from fnmatch import fnmatch

    if MOVED_ANCHOR_UNIT_RE.fullmatch(unit):
        return True
    if not unit or "/" in unit or unit in (".", "..") or not re.fullmatch(r"[A-Za-z0-9._-]+", unit):
        return False
    return any(
        fnmatch(unit, pattern.rstrip("/").removesuffix("/index.html"))
        for pattern in EXTRA_UNIT_GLOBS
    )


def apply_moved_anchors(site, mapping_file, *, editions=None):
    """Validate and install redirects in the staged canonical and translated editions."""
    import json
    import logging
    import posixpath
    from functools import lru_cache
    from html.parser import HTMLParser
    from pathlib import Path
    from urllib.parse import quote, unquote

    site, mapping_file = Path(site), Path(mapping_file)
    if not mapping_file.exists():
        return

    secondary = "en" if CANONICAL_LANGUAGE == "ko" else "ko"
    edition_prefixes = tuple(editions) if editions is not None else ("", secondary)

    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"Duplicate moved anchor key: {key!r}")
            result[key] = value
        return result

    class Anchors(HTMLParser):
        def __init__(self):
            super().__init__()
            self.ids = set()

        def handle_starttag(self, tag, attrs):
            for key, value in attrs:
                if key == "id" or (tag == "a" and key == "name"):
                    self.ids.add(value)

    @lru_cache(maxsize=None)
    def anchors(page):
        parsed = Anchors()
        if page.is_file():
            parsed.feed(page.read_text(encoding="utf-8"))
            parsed.close()
        return parsed.ids

    data = json.loads(mapping_file.read_text(encoding="utf-8"), object_pairs_hook=unique)
    if not isinstance(data, dict):
        raise ValueError(f"Expected a chapter map in {mapping_file}")

    updates = {}
    for chapter, moved in data.items():
        if not isinstance(chapter, str) or not _is_valid_moved_unit(chapter) or not isinstance(moved, dict):
            raise ValueError(f"Invalid moved anchor chapter: {chapter!r}")
        if not moved:
            continue
        for edition in edition_prefixes:
            root = site / edition
            source = root / chapter / "index.html"
            if not source.is_file():
                raise ValueError(f"Moved anchor source page missing: {source}")
            redirects = {}
            for old, target in moved.items():
                if not old or old.startswith("#") or not isinstance(target, str):
                    raise ValueError(f"Invalid moved anchor in {chapter}: {old!r}")
                path, _, fragment = target.partition("#")
                if not fragment or not re.fullmatch(r"(?:[\w.-]+/)*[\w.-]+/?", path):
                    raise ValueError(f"Invalid moved anchor target: {target!r}")
                if any(part in (".", "..") for part in path.rstrip("/").split("/")):
                    raise ValueError(f"Invalid moved anchor target: {target!r}")
                file = path + "index.html" if path.endswith("/") else path
                anchor = unquote(fragment, errors="strict")
                if anchor not in anchors(root / file):
                    raise ValueError(f"Moved anchor target missing: {root / file}#{anchor}")
                relative = posixpath.relpath(path, chapter) + ("/" if path.endswith("/") else "")
                redirects[old] = f"{relative}#{quote(anchor, safe='')}"
            shadowed = moved.keys() & anchors(source)
            if shadowed:
                names = ", ".join(repr(name) for name in sorted(shadowed))
                logging.getLogger(__name__).warning(
                    "Moved anchors already present on %s: %s", source, names
                )
            # JSON is embedded in a script element, so escape any possible closing tag.
            encoded = json.dumps(json.dumps(redirects, ensure_ascii=True)).replace("<", "\\u003c")
            script = _MOVED_ANCHOR_SCRIPT.replace("REDIRECT_TABLE", encoded)
            before, end, after = source.read_text(encoding="utf-8").rpartition("</body>")
            if not end:
                raise ValueError(f"Missing body close in moved anchor source: {source}")
            before = re.sub(r"<script data-textbook-moved-anchors>.*?</script>", "", before, flags=re.S)
            updates[source] = before + script + end + after

    for source, html in updates.items():
        source.write_text(html, encoding="utf-8")


_MOVED_ANCHOR_SCRIPT = """<script data-textbook-moved-anchors>
(() => {
  const moved = JSON.parse(REDIRECT_TABLE);
  function redirect() {
    let anchor;
    try {
      anchor = decodeURIComponent(location.hash.slice(1));
    } catch (error) {
      if (error instanceof URIError) return;
      throw error;
    }
    if (!Object.hasOwn(moved, anchor) || document.getElementById(anchor) ||
        Array.from(document.getElementsByName(anchor)).some(node => node.localName === "a")) {
      return;
    }
    location.replace(new URL(moved[anchor], location.href).href);
  }
  redirect();
  addEventListener("hashchange", redirect);
})();
</script>"""

