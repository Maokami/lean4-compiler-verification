"""Enhance static Lean source pages and textbook chapters with Codespaces and lean4web Playground links."""
from collections import Counter
from html import escape, unescape
from html.parser import HTMLParser
import json
import os
from pathlib import Path
import re
from urllib.parse import parse_qsl, quote, unquote, urlsplit

ROOT = Path(__file__).resolve().parent
LEAN_MODULE = "ToyJaxBook"
BOOK_DIR = ROOT / LEAN_MODULE
CONFIG_FILE = ROOT / "lean-playground.json"

REPOSITORY = "Maokami/lean4-compiler-verification"
DEFAULT_BRANCH = "main"
CANONICAL_LANGUAGE = "en"
EXTRA_UNIT_GLOBS = []
REPO = f"https://github.com/{REPOSITORY}"
REPO_BLOB_BASE = f"{REPO}/blob/{DEFAULT_BRANCH}"
REPO_RAW_BASE = f"https://raw.githubusercontent.com/{REPOSITORY}/{DEFAULT_BRANCH}"
CODESPACES_URL = f"https://codespaces.new/{REPOSITORY}?quickstart=1"
DEFAULT_PROJECT = LEAN_MODULE
DEFAULT_EXCLUDED_DIRS = frozenset({"Translations", "Ko", "Sheets", "Diagrams"})

DEFAULT_UNIT_GLOBS = (
    "chapter-*/index.html",
    "appendix-*/index.html",
    "part-*/index.html",
    "workbook-*/index.html",
    "preface/index.html",
    "practice/index.html",
)

LEAN_THEME_BOOTSTRAP = (
    '<script data-textbook-theme-sync>'
    '(()=>{const d=document.documentElement,b=d.hasAttribute("data-textbook-dark");'
    'function s(){try{const r=localStorage.getItem("textbook-reader:theme")??localStorage.getItem("pl-reader:theme");'
    'if(!r){d.toggleAttribute("data-textbook-dark",b);return;}'
    'let m=r;try{m=JSON.parse(r);}catch{}'
    'const p=typeof matchMedia==="function"&&matchMedia("(prefers-color-scheme: dark)").matches;'
    'd.toggleAttribute("data-textbook-dark",m==="dark"||(m==="system"&&p));}catch{}}'
    's();addEventListener("storage",s);'
    'if(typeof matchMedia==="function")matchMedia("(prefers-color-scheme: dark)").addEventListener("change",s);})();'
    '</script>'
)

KOREAN_PAGE_RE = re.compile(r'<html\b[^>]*\blang="ko"(?:\s|>)')
LEAN_HREF_RE = re.compile(r'href="(lean/([A-Za-z0-9_.-]+)\.html(?:#([^"]+))?)"')
DETAIL_RE = re.compile(
    r'<details class="reading-detail"[^>]*\bdata-detail-kind="lean"[^>]*>.*?</details>',
    re.S,
)
INLINE_FULL_PROOF_RE = re.compile(
    r'\s*<a href="lean/[^"]+">(?:View full proof[^<]*|[^<]*전체 증명 보기)</a>\.?(?=\s*</p>)',
    re.S,
)
LEAN_LAB_OPEN_RE = re.compile(r'(<div class="lean-lab"(?:\s+[^>]*)?)(>)')
LEAN_ROW_RE = re.compile(
    r'(<li class="lean-module-row" data-lean-module="([A-Za-z0-9_.-]+)">)(.*?)(</li>)',
    re.S,
)
SOURCES_APPENDIX_RE = re.compile(
    r'(<details class="chapter-appendix" data-kind="sources"(?:\s+[^>]*)?>)(.*?)(</details>)',
    re.S,
)


SHEET_PANEL_RE = re.compile(r'<section class="sheet-panel"[^>]*>.*?</section>', re.S)
SHEET_PATH_RE = re.compile(r"lean/(?:ko/|en/)?[A-Za-z0-9_.-]+\.lean")
CARD_CHECK_RE = re.compile(r'<details\b([^>]*)>\s*<summary\b[^>]*>(.*?)</summary>(.*?)</details>', re.S)


def unit_page_patterns(extra_globs=None):
    """Return canonical and translated edition globs for chapters, appendices, parts, and workbooks."""
    secondary = "en" if CANONICAL_LANGUAGE == "ko" else "ko"
    raw = list(DEFAULT_UNIT_GLOBS)
    for item in (EXTRA_UNIT_GLOBS if extra_globs is None else extra_globs):
        norm = item.strip().lstrip("/")
        if not norm:
            continue
        if not norm.endswith(".html"):
            norm = norm.rstrip("/") + "/index.html"
        if norm not in raw:
            raw.append(norm)
    patterns = []
    for pat in raw:
        for prefix in ("", f"{secondary}/"):
            full = prefix + pat
            if full not in patterns:
                patterns.append(full)
    return tuple(patterns)


def add_sheet_actions(html, base_url, project, site_url):
    label = "▶ Playground에서 열기" if KOREAN_PAGE_RE.search(html) else "▶ Open in Playground"

    def add_panel_actions(panel):
        if 'data-sheet-playground=' in panel[0]:
            return panel[0]

        pieces = []
        start = 0
        for path, kind, end in ChapterLinks(panel[0]).sheet_downloads:
            href = f"{base_url}/#project={fixed_encode(project)}&url={fixed_encode(site_url + path)}"
            pieces.append(panel[0][start:end])
            pieces.append(
                f' <a class="lean-action-btn lean-playground-btn" '
                f'data-sheet-playground="{escape(kind, quote=True)}" href="{escape(href, quote=True)}" '
                f'target="_blank" rel="noopener noreferrer">{label}</a>'
            )
            start = end
        return "".join(pieces) + panel[0][start:]

    updated = SHEET_PANEL_RE.sub(add_panel_actions, html)
    if updated != html:
        updated = inject_head_tag(updated, '<link rel="stylesheet" href="static/lean-playground.css">')
    return updated


class ChapterLinks(HTMLParser):
    def __init__(self, html):
        super().__init__()
        self.html = html
        self.line_offsets = [0, *(line.end() for line in re.finditer(r"\n", html))]
        self.links = []
        self.sheet_downloads = []
        self.current_sheet = None
        self.feed(html)

    def handle_starttag(self, tag, attrs):
        if tag != "a":
            return
        link = dict(attrs)
        self.links.append(link)
        path, kind = link.get("href"), link.get("data-sheet")
        self.current_sheet = None
        if "download" in link and kind and path and SHEET_PATH_RE.fullmatch(path):
            self.current_sheet = (path, kind)

    def handle_endtag(self, tag):
        if tag == "a" and self.current_sheet:
            line, column = self.getpos()
            start = self.line_offsets[line - 1] + column
            end = self.html.index(">", start) + 1
            self.sheet_downloads.append((*self.current_sheet, end))
            self.current_sheet = None


def check_playground_chapter(page, site, base_url, project, known_modules, inline_sources, site_url):
    """Check proof destinations and independently decode actions in rendered chapter HTML."""
    for attrs, summary, body in CARD_CHECK_RE.findall(page):
        plain_summary = unescape(re.sub(r"<[^>]+>", "", summary))
        named = re.match(r"\s*Lean 4(?:\s+(?:formalization|형식화)(?:\s|$)|\s*·)", plain_summary)
        classified = 'data-detail-kind="lean"' in attrs
        if not (named or classified):
            continue
        if not classified or re.search(r'\sopen(?:[\s=]|$)', attrs):
            raise ValueError("Lean formalization card must be classified and collapsed")
        links = ChapterLinks(body).links
        targets = {}
        for link in links:
            match = re.fullmatch(r"lean/([\w.-]+)\.html(?:#(.+))?", link.get("href", ""))
            if not match or match[1] == "index":
                continue
            module, anchor = match.groups()
            proof = site / "lean" / f"{module}.html"
            if not proof.is_file() or (
                anchor and f'id="{escape(unquote(anchor), quote=True)}"' not in proof.read_text(encoding="utf-8")
            ):
                raise ValueError(f"Missing Lean proof destination: {link['href']}")
            if anchor:
                targets[module] = targets.get(module, 0) + 1
            else:
                targets.setdefault(module, 0)
        if not targets or any(count == 0 for count in targets.values()):
            raise ValueError("Expected a declaration link per module in Lean formalization card")

        expected = []
        if base_url:
            for module in targets:
                if module in known_modules:
                    raw = f"{REPO_RAW_BASE}/verso/{LEAN_MODULE}/{known_modules[module]}"
                    expected.append(("project", project, "url", raw))
                else:
                    expected.append(("project", project, "code", inline_sources.get(module)))
        run_links = [link["href"] for link in links if "lean-playground-btn" in link.get("class", "").split()]
        _check_run_links(run_links, expected, base_url)

    for panel in SHEET_PANEL_RE.findall(page):
        parsed = ChapterLinks(panel)
        expected = []
        if base_url:
            for path, _, _ in parsed.sheet_downloads:
                if not (site / path).is_file():
                    raise ValueError(f"Missing published Lean sheet: {path}")
                expected.append(("project", project, "url", site_url + path))
        _check_run_links(
            [link["href"] for link in parsed.links if "data-sheet-playground" in link], expected, base_url
        )


def _check_run_links(links, expected, base_url):
    decoded = []
    for href in links:
        base, sep, fragment = href.partition("#")
        if not (sep and base_url and base == f"{base_url}/"):
            raise ValueError(f"Unexpected Playground destination: {base}")
        pairs = parse_qsl(fragment, keep_blank_values=True, strict_parsing=True)
        decoded.append(tuple(value for pair in pairs for value in pair))
    if Counter(decoded) != Counter(expected):
        raise ValueError("Playground actions do not match the rendered Lean links")


def fixed_encode(text):
    """Percent-encode text consistently with lean4web's fixedEncodeURIComponent."""
    return quote(text, safe="")


def validate_playground_url(raw_url):
    """Validate and normalize a lean4web base URL, or return None if empty."""
    url = (raw_url or "").strip()
    if not url:
        return None
    if any(ch.isspace() for ch in url):
        raise ValueError(f"Invalid LEAN_PLAYGROUND_URL (contains whitespace): {url!r}")
    parts = urlsplit(url)
    if not parts.netloc or not parts.hostname or parts.username is not None or parts.password is not None:
        raise ValueError(f"Invalid LEAN_PLAYGROUND_URL (missing or invalid host): {url!r}")
    if parts.netloc.endswith(":"):
        raise ValueError(f"Invalid LEAN_PLAYGROUND_URL (empty port): {url!r}")
    try:
        port = parts.port
    except ValueError as exc:
        raise ValueError(f"Invalid LEAN_PLAYGROUND_URL (invalid port): {url!r}") from exc
    if port is not None and not (1 <= port <= 65535):
        raise ValueError(f"Invalid LEAN_PLAYGROUND_URL (port out of range): {url!r}")
    local_http = parts.scheme == "http" and parts.hostname in ("localhost", "127.0.0.1")
    if parts.scheme != "https" and not local_http:
        raise ValueError(f"Invalid LEAN_PLAYGROUND_URL (must use https): {url!r}")
    if "?" in url or "#" in url or parts.query or parts.fragment:
        raise ValueError(f"Invalid LEAN_PLAYGROUND_URL (must be a clean base URL): {url!r}")
    return url.rstrip("/")


def _load_config_dict(config_path=None):
    path = Path(config_path) if config_path else Path(os.environ.get("LEAN_PLAYGROUND_CONFIG", CONFIG_FILE))
    if not path.is_file():
        return {}
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ValueError(f"Invalid Lean playground config in {path}")
    return data


def playground_config(config_path=None):
    """Load (playground_url, project) from env vars and optional static config JSON."""
    data = _load_config_dict(config_path)
    env_url = os.environ.get("LEAN_PLAYGROUND_URL")
    raw_url = env_url if (env_url is not None and env_url.strip()) else data.get("playground_url", "")
    url = validate_playground_url(raw_url)
    env_project = os.environ.get("LEAN_PLAYGROUND_PROJECT")
    project = (
        env_project.strip()
        if (env_project is not None and env_project.strip())
        else str(data.get("project", DEFAULT_PROJECT)).strip() or DEFAULT_PROJECT
    )
    if not re.fullmatch(r"[A-Za-z0-9._-]+", project):
        raise ValueError(f"Invalid Lean playground project name: {project!r}")
    return url, project


def lean_module_paths(book_dir=None, source_dirs=None, excluded_dirs=None):
    """Map Lean formalization module names to paths relative to verso/<lean_module>."""
    base = Path(book_dir) if book_dir else BOOK_DIR
    if not base.is_dir():
        return {}
    excluded = set(DEFAULT_EXCLUDED_DIRS if excluded_dirs is None else excluded_dirs)
    if source_dirs:
        subdirs = [base / name for name in source_dirs if (base / name).is_dir()]
    else:
        subdirs = [
            p for p in sorted(base.iterdir())
            if p.is_dir() and p.name not in excluded and not p.name.startswith(".")
        ]
    paths = {}
    for subdir in subdirs:
        for lean_file in sorted(subdir.rglob("*.lean")):
            rel = lean_file.relative_to(base).as_posix()
            stem = lean_file.stem
            qual = ".".join(lean_file.relative_to(base).with_suffix("").parts)
            paths[qual] = rel
            if stem not in paths:
                paths[stem] = rel
    return paths


def _resolve_module_relpath(module_name, known_modules):
    if isinstance(known_modules, dict):
        return known_modules.get(module_name)
    return None


def extract_code_from_lean_html(html_text):
    """Recover plain Lean source code from a generated lean/<Module>.html page."""
    match = re.search(r"<pre><code>(.*?)</code></pre>", html_text, re.S)
    if not match:
        return None
    stripped = re.sub(r"<[^>]+>", "", match.group(1))
    return unescape(stripped)


def playground_link(base_url, project, module_name=None, known_modules=None, inline_sources=None):
    """Build a lean4web URL for the project or a specific Lean module."""
    if not base_url:
        return None
    proj = fixed_encode(project)
    if not module_name:
        return f"{base_url}/#project={proj}"
    modules = lean_module_paths() if known_modules is None else known_modules
    relpath = _resolve_module_relpath(module_name, modules)
    if relpath:
        raw_url = f"{REPO_RAW_BASE}/verso/{LEAN_MODULE}/{relpath}"
        return f"{base_url}/#project={proj}&url={fixed_encode(raw_url)}"
    if inline_sources and module_name in inline_sources:
        return f"{base_url}/#project={proj}&code={fixed_encode(inline_sources[module_name])}"
    return None


def inject_head_tag(html_text, tag):
    """Insert a stylesheet/script tag into <head> once."""
    if tag in html_text or "</head>" not in html_text:
        return html_text
    return html_text.replace("</head>", f"{tag}</head>", 1)


def enhance_lean_source_pages(site, base_url, project, known_modules):
    """Add toolbar, dark-theme sync bootstrap, target highlight script/CSS, and actions to lean/*.html."""
    lean_dir = site / "lean"
    if not lean_dir.is_dir():
        return {}

    inline_sources = {}
    for page in sorted(lean_dir.glob("*.html")):
        if page.stem != "index" and page.stem not in known_modules:
            code = extract_code_from_lean_html(page.read_text(encoding="utf-8"))
            if code:
                inline_sources[page.stem] = code

    css_tag = '<link rel="stylesheet" href="../static/lean-playground.css">'
    js_tag = '<script defer src="../static/lean-playground.js"></script>'

    for page in sorted(lean_dir.glob("*.html")):
        html_text = page.read_text(encoding="utf-8")
        if "</h1>" not in html_text or 'class="lean-toolbar"' in html_text:
            continue
        if "data-textbook-theme-sync" not in html_text:
            html_text = inject_head_tag(html_text, LEAN_THEME_BOOTSTRAP)
        html_text = inject_head_tag(html_text, css_tag)
        if page.stem == "index":
            tree_url = f"{REPO}/tree/{DEFAULT_BRANCH}/verso/{LEAN_MODULE}"
            buttons = [
                (
                    f'<a class="lean-action-btn" href="{escape(tree_url, quote=True)}"'
                    ' target="_blank" rel="noopener noreferrer">Browse on GitHub ↗</a>'
                ),
                (
                    f'<a class="lean-action-btn" href="{escape(CODESPACES_URL, quote=True)}"'
                    ' target="_blank" rel="noopener noreferrer">Open in GitHub Codespaces ↗</a>'
                ),
            ]
            pg = playground_link(base_url, project)
            if pg:
                buttons.append(
                    f'<a class="lean-action-btn lean-playground-btn" href="{escape(pg, quote=True)}"'
                    ' target="_blank" rel="noopener noreferrer">Run in Playground ↗</a>'
                )
            toolbar = (
                '<div class="lean-toolbar" role="region" aria-label="Lean environment actions">'
                + "".join(buttons)
                + "</div>"
            )
            if base_url:
                def add_row_chip(match):
                    start, mod_name, body, end = match.groups()
                    if 'class="lean-row-playground"' in body:
                        return match.group(0)
                    mod_pg = playground_link(base_url, project, mod_name, known_modules, inline_sources)
                    if not mod_pg:
                        return match.group(0)
                    chip = (
                        f'<a class="lean-row-playground" href="{escape(mod_pg, quote=True)}"'
                        f' target="_blank" rel="noopener noreferrer"'
                        f' aria-label="Run {escape(mod_name, quote=True)} in Playground">Playground ↗</a>'
                    )
                    return start + body + chip + end

                html_text = LEAN_ROW_RE.sub(add_row_chip, html_text)
        else:
            html_text = inject_head_tag(html_text, js_tag)
            relpath = _resolve_module_relpath(page.stem, known_modules)
            if relpath:
                github_url = f"{REPO_BLOB_BASE}/verso/{LEAN_MODULE}/{relpath}"
            else:
                session_match = re.search(r"<h1>(?:Session|Ch\.)\s*(\d+)\s*·", html_text)
                if session_match:
                    github_url = f"{REPO_BLOB_BASE}/verso/{LEAN_MODULE}/Ch{int(session_match.group(1)):02d}.lean"
                else:
                    github_url = f"{REPO}/tree/{DEFAULT_BRANCH}/verso/{LEAN_MODULE}"
            buttons = [
                (
                    f'<a class="lean-action-btn" href="{escape(github_url, quote=True)}"'
                    ' target="_blank" rel="noopener noreferrer">View on GitHub ↗</a>'
                ),
                (
                    f'<a class="lean-action-btn" href="{escape(CODESPACES_URL, quote=True)}"'
                    ' target="_blank" rel="noopener noreferrer">Open in GitHub Codespaces ↗</a>'
                ),
            ]
            pg = playground_link(base_url, project, page.stem, known_modules, inline_sources)
            if pg:
                buttons.append(
                    f'<a class="lean-action-btn lean-playground-btn" href="{escape(pg, quote=True)}"'
                    ' target="_blank" rel="noopener noreferrer">Run in Playground ↗</a>'
                )
            buttons.append('<span class="lean-target-badge" hidden aria-live="polite"></span>')
            toolbar = (
                '<div class="lean-toolbar" role="region" aria-label="Lean source actions">'
                + "".join(buttons)
                + "</div>"
            )

        html_text = html_text.replace("</h1>", "</h1>" + toolbar, 1)
        page.write_text(html_text, encoding="utf-8")

    return inline_sources


def enhance_chapter_page(html_text, base_url, project, known_modules, inline_sources):
    """Add Playground buttons to Lean disclosure cards, workbook config, and Codespaces links to Sources."""
    if "<main>" not in html_text:
        return html_text

    ko = KOREAN_PAGE_RE.search(html_text)
    changed = False

    if base_url:
        def add_card_actions(match):
            nonlocal changed
            block = match.group(0)
            if 'class="lean-card-actions"' in block:
                return block
            module_order = []
            module_hrefs = {}
            for m in LEAN_HREF_RE.finditer(block):
                full_href, name = m.group(1), m.group(2)
                if name == "index":
                    continue
                if name not in module_hrefs:
                    module_order.append(name)
                    module_hrefs[name] = []
                if full_href not in module_hrefs[name]:
                    module_hrefs[name].append(full_href)
            if not module_order:
                return block

            single_promoted = False
            cleaned = block
            if len(module_order) == 1 and len(module_hrefs[module_order[0]]) == 1:
                candidate, removed = INLINE_FULL_PROOF_RE.subn("", block)
                if removed > 0:
                    cleaned = candidate
                    single_promoted = True

            links = []
            for name in module_order:
                pg = playground_link(base_url, project, name, known_modules, inline_sources)
                if not pg:
                    continue
                if len(module_order) == 1:
                    if single_promoted:
                        view_label = "전체 증명 보기" if ko else "View full proof"
                        links.append(
                            f'<a class="lean-action-btn" href="{escape(module_hrefs[name][0], quote=True)}">'
                            f'{escape(view_label)}</a>'
                        )
                    pg_label = "Playground에서 실행 ↗" if ko else "Run in Playground ↗"
                else:
                    pg_label = f"{name}.lean Playground에서 실행 ↗" if ko else f"Run {name}.lean in Playground ↗"
                links.append(
                    f'<a class="lean-action-btn lean-playground-btn" href="{escape(pg, quote=True)}"'
                    f' target="_blank" rel="noopener noreferrer">{escape(pg_label)}</a>'
                )
            if not links:
                return block
            changed = True
            bar = '<div class="lean-card-actions">' + "".join(links) + "</div>"
            return cleaned[:-len("</details>")] + bar + "</details>"

        html_text = DETAIL_RE.sub(add_card_actions, html_text)

        if 'class="lean-lab"' in html_text and 'data-playground-url=' not in html_text:
            html_text, count = LEAN_LAB_OPEN_RE.subn(
                lambda m: (
                    f'{m.group(1)} data-playground-url="{escape(base_url, quote=True)}"'
                    f' data-playground-project="{escape(project, quote=True)}"{m.group(2)}'
                ),
                html_text,
                count=1,
            )
            if count:
                changed = True

    chapter_modules = []
    for m in LEAN_HREF_RE.finditer(html_text):
        name = m.group(2)
        if name != "index" and name not in chapter_modules:
            chapter_modules.append(name)

    if chapter_modules and 'class="lean-env-links"' not in html_text:
        def add_sources_links(match):
            nonlocal changed
            start, body, end = match.groups()
            parts = [
                (
                    f'<a href="{escape(CODESPACES_URL, quote=True)}" target="_blank"'
                    f' rel="noopener noreferrer">{"GitHub Codespaces에서 열기 ↗" if ko else "Open in GitHub Codespaces ↗"}</a>'
                ),
            ]
            primary = chapter_modules[0] if len(chapter_modules) == 1 else None
            pg = playground_link(base_url, project, primary, known_modules, inline_sources)
            if pg:
                parts.append(
                    f'<a href="{escape(pg, quote=True)}" target="_blank"'
                    f' rel="noopener noreferrer">{"Playground에서 실행 ↗" if ko else "Run in Playground ↗"}</a>'
                )
            prefix = "Lean 4 실행 환경: " if ko else "Lean 4 workspace: "
            changed = True
            return start + body + f'<p class="lean-env-links">{prefix}' + " · ".join(parts) + "</p>" + end

        html_text = SOURCES_APPENDIX_RE.sub(add_sources_links, html_text, count=1)

    if changed:
        html_text = inject_head_tag(html_text, '<link rel="stylesheet" href="static/lean-playground.css">')
    return html_text


def enhance_home_page(html_text, base_url, project, has_lean_index=True):
    """Insert a compact Lean 4 practice environment banner on English and Korean homepages."""
    if 'class="titlepage"' not in html_text or 'class="lean-env-banner"' in html_text:
        return html_text
    main_idx = html_text.find("<main")
    if main_idx == -1:
        return html_text
    toc_marker = '<div class="course-toc">'
    toc_idx = html_text.find(toc_marker, main_idx)
    if toc_idx == -1:
        return html_text

    ko = KOREAN_PAGE_RE.search(html_text)
    aria = "Lean 4 실습 환경" if ko else "Lean 4 practice environment"
    summary = (
        "<strong>Lean 4 실습 환경:</strong> 검증된 Lean 4 증명 소스를 살펴보거나 브라우저에서 바로 Lean 4 작업 공간을 열 수 있습니다."
        if ko
        else "<strong>Lean 4 environment:</strong> Browse the checked Lean 4 proofs or open the full Lean 4 workspace directly in your browser."
    )
    buttons = []
    if has_lean_index:
        buttons.append(
            f'<a class="lean-action-btn" href="lean/index.html">{"Lean 소스 보기" if ko else "Browse Lean sources"}</a>'
        )
    buttons.append(
        f'<a class="lean-action-btn" href="{escape(CODESPACES_URL, quote=True)}"'
        f' target="_blank" rel="noopener noreferrer">{"GitHub Codespaces에서 열기 ↗" if ko else "Open in GitHub Codespaces ↗"}</a>'
    )
    pg = playground_link(base_url, project)
    if pg:
        buttons.append(
            f'<a class="lean-action-btn lean-playground-btn" href="{escape(pg, quote=True)}"'
            f' target="_blank" rel="noopener noreferrer">{"Playground에서 실행 ↗" if ko else "Run in Playground ↗"}</a>'
        )
    banner = (
        f'<aside class="lean-env-banner" aria-label="{escape(aria, quote=True)}">'
        f"<p>{summary}</p>"
        f'<div class="lean-env-actions">{"".join(buttons)}</div>'
        "</aside>"
    )
    heading_match = re.search(
        r'(?:<section>\s*)?(?:<section id="book-search"[^>]*></section>\s*'
        r'(?:<script[^>]*></script>\s*)?)?<h2>\s*(?:Contents|차례)\s*</h2>',
        html_text[main_idx:toc_idx],
        re.S,
    )
    insert_idx = main_idx + heading_match.start() if heading_match else toc_idx
    html_text = html_text[:insert_idx] + banner + html_text[insert_idx:]
    return inject_head_tag(html_text, '<link rel="stylesheet" href="static/lean-playground.css">')


def enhance_lean_playground(site, config_path=None, *, dark_mode=False):
    """Apply Lean actions and optionally enable the dark theme on a built site."""
    site = Path(site)
    data = _load_config_dict(config_path)
    base_url, project = playground_config(config_path)
    known_modules = lean_module_paths(
        source_dirs=data.get("source_dirs"),
        excluded_dirs=data.get("excluded_dirs"),
    )
    inline_sources = enhance_lean_source_pages(site, base_url, project, known_modules)
    has_lean_index = (site / "lean" / "index.html").is_file()
    owner, repo = REPOSITORY.split("/")
    default_site_url = f"https://{owner.lower()}.github.io/"
    if repo.lower() != f"{owner.lower()}.github.io":
        default_site_url += f"{repo}/"
    site_url = (os.environ.get("BOOK_SITE_URL") or default_site_url).rstrip("/") + "/"

    secondary = "en" if CANONICAL_LANGUAGE == "ko" else "ko"
    for rel in ("index.html", f"{secondary}/index.html"):
        home = site / rel
        if home.is_file():
            updated = enhance_home_page(
                home.read_text(encoding="utf-8"),
                base_url,
                project,
                has_lean_index=has_lean_index,
            )
            home.write_text(updated, encoding="utf-8")

    seen_pages = set()
    for pattern in unit_page_patterns(data.get("extra_unit_globs")):
        for page in sorted(site.glob(pattern)):
            if page in seen_pages or not page.is_file():
                continue
            seen_pages.add(page)
            updated = enhance_chapter_page(
                page.read_text(encoding="utf-8"), base_url, project, known_modules, inline_sources
            )
            if base_url:
                updated = add_sheet_actions(updated, base_url, project, site_url)
            try:
                check_playground_chapter(updated, site, base_url, project, known_modules, inline_sources, site_url)
            except ValueError as exc:
                raise ValueError(f"{page.relative_to(site)}: {exc}") from exc
            page.write_text(updated, encoding="utf-8")

    if dark_mode:
        for page in sorted(site.rglob("*.html")):
            html = page.read_text(encoding="utf-8")
            updated = re.sub(
                r"(<html(?=[\s>])(?![^>]*\sdata-textbook-dark(?:[\s=>]))[^>]*)(>)",
                r"\1 data-textbook-dark\2", html, count=1,
            )
            if updated != html:
                page.write_text(updated, encoding="utf-8")
