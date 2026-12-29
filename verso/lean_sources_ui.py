"""Reusable static Lean source viewer and part-grouped lean/index.html renderer."""
from html import escape, unescape
from pathlib import Path
import re
import shutil

LEAN_MODULE = "ToyJaxBook"
DEFAULT_EXCLUDED_DIRS = frozenset({"Translations", "Ko", "Sheets", "Diagrams"})

DECLARATION = re.compile(
    r"^(?:@\[[^\]]+\] )*(?:(?:private|noncomputable|protected) )*"
    r"(?:inductive|structure|theorem|lemma|abbrev|def)\s+([\w']+(?:\.[\w']+)*)"
)

SOURCE_CSS = """
:root {
  --lean-ink: #192631;
  --lean-muted: #526578;
  --lean-accent: #20554a;
  --lean-accent-dark: #163d35;
  --lean-border: #dfe6e9;
  --lean-surface: #f5f8f7;
}
* { box-sizing: border-box; }
body {
  margin: 0;
  font: 1rem/1.6 system-ui, -apple-system, BlinkMacSystemFont, "Apple SD Gothic Neo", "Noto Sans KR", "Noto Sans CJK KR", "Malgun Gothic", sans-serif;
  color: var(--lean-ink);
  background: #ffffff;
}
a { color: var(--lean-accent); }
a:hover { color: var(--lean-accent-dark); }
.lean-header {
  border-bottom: 1px solid #e4e9ec;
  background: #fafcfb;
}
.lean-header-inner {
  max-width: 72rem;
  margin: 0 auto;
  padding: 0.72rem 1.5rem;
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  justify-content: space-between;
  gap: 0.5rem 1rem;
}
.lean-nav {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.4rem 0.55rem;
  font-size: 0.92rem;
}
.lean-nav a {
  color: #2b3f4a;
  text-decoration: none;
  font-weight: 500;
}
.lean-nav a:hover,
.lean-nav a:focus-visible {
  color: var(--lean-accent);
  text-decoration: underline;
  text-underline-offset: 0.18em;
}
.lean-nav .lean-brand {
  font-weight: 650;
  color: #162a33;
}
.lean-nav .lean-sep {
  color: #95a5ae;
  user-select: none;
}
.lean-nav .lean-current {
  color: var(--lean-accent);
  font-weight: 600;
}
.lean-editions {
  display: inline-flex;
  align-items: center;
  gap: 0.45rem;
  font-size: 0.86rem;
}
.lean-edition-pill {
  display: inline-flex;
  align-items: center;
  padding: 0.24rem 0.62rem;
  border: 1px solid #cdd8d4;
  border-radius: 4px;
  background: #ffffff;
  color: #243b36;
  text-decoration: none;
  font-weight: 500;
  white-space: nowrap;
  transition: background-color 0.14s ease, border-color 0.14s ease;
}
.lean-edition-pill:hover,
.lean-edition-pill:focus-visible {
  background: #eef4f2;
  border-color: var(--lean-accent);
  color: var(--lean-accent-dark);
}
main {
  max-width: 72rem;
  margin: 0 auto;
  padding: 1.75rem 1.5rem 2.5rem;
}
h1 {
  margin: 0 0 0.45rem;
  font-size: clamp(1.4rem, 1.8vw + 0.95rem, 1.85rem);
  line-height: 1.28;
  letter-spacing: -0.015em;
  color: #162a33;
  overflow-wrap: anywhere;
}
.lean-title-ko {
  font-weight: 500;
  font-size: 0.72em;
  color: var(--lean-muted);
}
.lean-intro {
  margin: 0.25rem 0 1.2rem;
  color: #3a4c59;
  font-size: 0.95rem;
  line-height: 1.62;
  max-width: 56rem;
  word-break: keep-all;
}
.lean-module-meta {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.35rem 0.5rem;
  margin: 0.25rem 0 0.95rem;
  color: var(--lean-muted);
  font-size: 0.92rem;
  word-break: keep-all;
}
.lean-module-meta .lean-ch-pill {
  display: inline-flex;
  align-items: center;
  padding: 0.14rem 0.55rem;
  border: 1px solid #c9dad4;
  border-radius: 999px;
  background: #eaf2ef;
  color: var(--lean-accent-dark);
  font-weight: 600;
  font-size: 0.82rem;
  font-variant-numeric: tabular-nums;
  text-decoration: none;
  transition: background-color 0.14s ease, border-color 0.14s ease;
}
.lean-module-meta a.lean-ch-pill:hover,
.lean-module-meta a.lean-ch-pill:focus-visible {
  background: #dceae5;
  border-color: var(--lean-accent);
  color: var(--lean-accent-dark);
}
.lean-group {
  margin: 2rem 0 0;
}
.lean-group:first-of-type {
  margin-top: 1.35rem;
}
.lean-group h2 {
  display: flex;
  flex-wrap: wrap;
  align-items: baseline;
  gap: 0.35rem 0.7rem;
  margin: 0 0 0.35rem;
  padding-bottom: 0.45rem;
  border-bottom: 1.5px solid #d5e0dd;
  color: #1b433b;
  font-size: 1.06rem;
  font-weight: 650;
  letter-spacing: -0.01em;
}
.lean-group-ko {
  font-size: 0.88rem;
  font-weight: 500;
  color: var(--lean-muted);
}
.lean-module-list,
.lean-download-list {
  list-style: none;
  margin: 0;
  padding: 0;
}
.lean-download-list li {
  padding: 0.45rem 0.55rem;
  border-bottom: 1px solid #e7ecee;
  font-size: 0.9rem;
  overflow-wrap: anywhere;
}
.lean-module-row {
  display: flex;
  align-items: center;
  gap: 0.65rem;
  border-bottom: 1px solid #e7ecee;
  transition: background-color 0.14s ease;
}
.lean-module-row:last-child {
  border-bottom-color: #dce4e7;
}
.lean-module-row:hover {
  background: #f4f7f6;
}
.lean-module-link {
  flex: 1 1 auto;
  min-width: 0;
  display: flex;
  align-items: baseline;
  gap: 0.75rem;
  padding: 0.62rem 0.55rem;
  color: #1f2933;
  text-decoration: none;
}
.lean-module-link:visited {
  color: #1f2933;
}
.lean-module-link:hover,
.lean-module-link:focus-visible {
  color: var(--lean-accent);
  text-decoration: none;
}
.lean-module-link:focus-visible {
  outline: 2px solid var(--lean-accent);
  outline-offset: -2px;
  border-radius: 3px;
}
.lean-ch-badge {
  flex: 0 0 5.3rem;
  font-size: 0.84rem;
  font-weight: 600;
  color: var(--lean-muted);
  font-variant-numeric: tabular-nums;
  white-space: nowrap;
}
.lean-module-link:hover .lean-ch-badge {
  color: var(--lean-accent);
}
.lean-module-info {
  flex: 1 1 auto;
  min-width: 0;
  display: flex;
  flex-direction: column;
  gap: 0.12rem;
}
.lean-module-name {
  font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
  font-size: 0.93rem;
  font-weight: 600;
  color: inherit;
  overflow-wrap: anywhere;
}
.lean-module-desc {
  font-size: 0.86rem;
  color: #4f606e;
  line-height: 1.45;
  word-break: keep-all;
}
.lean-row-playground {
  flex: none;
  margin-inline-end: 0.5rem;
  padding: 0.28rem 0.62rem;
  border: 1px solid #c3d0cc;
  border-radius: 4px;
  background: #ffffff;
  color: #1b433b;
  font-size: 0.8rem;
  font-weight: 550;
  text-decoration: none;
  white-space: nowrap;
  transition: background-color 0.14s ease, border-color 0.14s ease, color 0.14s ease;
}
.lean-row-playground:visited {
  color: #1b433b;
}
.lean-row-playground:hover,
.lean-row-playground:focus-visible {
  background: var(--lean-accent);
  border-color: var(--lean-accent);
  color: #ffffff;
}
pre {
  background: #f5f7f8;
  border: 1px solid #e2e8ec;
  border-radius: 5px;
  padding: 1rem 1.1rem;
  overflow-x: auto;
  tab-size: 2;
  font: 0.92rem/1.55 ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
}
code span:target {
  background: #fff1ac;
  outline: 2px solid #c18b17;
  scroll-margin-top: 3rem;
}
.license-notice {
  margin-top: 2.25rem;
  padding-top: 0.8rem;
  border-top: 1px solid #d5dbe0;
  font-size: 0.85rem;
  color: #4a5866;
}
.license-notice p { margin: 0; line-height: 1.5; }
.lean-mobile-trail { display: none; }
@media screen and (max-width: 640px) {
  .lean-header-inner { flex-wrap: nowrap; padding: 0.65rem 1rem; gap: 0.5rem; }
  .lean-nav { min-width: 0; display: block; }
  .lean-nav > :not(.lean-brand) { display: none; }
  .lean-nav .lean-brand { display: block; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  .lean-mobile-trail { display: block; margin-block: 0 0.6rem; }
  main { padding: 1.25rem 1rem 2rem; }
  .lean-module-row {
    flex-wrap: wrap;
    padding-bottom: 0.45rem;
  }
  .lean-module-link {
    width: 100%;
    gap: 0.5rem;
    padding: 0.55rem 0.35rem 0.25rem;
  }
  .lean-ch-badge {
    flex: 0 0 4.3rem;
    font-size: 0.8rem;
  }
  .lean-row-playground {
    display: inline-flex;
    align-items: center;
    min-height: 2.25rem;
    margin-top: 0.2rem;
    margin-inline-start: 4.85rem;
    margin-bottom: 0.25rem;
    padding: 0.36rem 0.78rem;
  }
  pre {
    padding: 0.8rem;
    font-size: 0.84rem;
  }
}

@media screen and (forced-colors: none) {
  html[data-textbook-dark] {
    color-scheme: dark;
    --lean-ink: #e6edf3;
    --lean-muted: #abbac7;
    --lean-accent: #9be3cb;
    --lean-accent-dark: #c2f3e2;
    --lean-border: #516471;
    --lean-surface: #202a32;
    --lean-canvas: #151a20;
    --lean-hover: #293641;
  }
  :where(html[data-textbook-dark]) body { background: var(--lean-canvas); }
  :where(html[data-textbook-dark]) :is(.lean-header, .lean-edition-pill, .lean-module-meta .lean-ch-pill, pre, .lean-row-playground) {
    background: var(--lean-surface);
    border-color: var(--lean-border);
    color: var(--lean-ink);
  }
  :where(html[data-textbook-dark]) :is(.lean-nav .lean-brand, .lean-nav a, .lean-module-link:visited, .lean-module-link, h1) {
    color: var(--lean-ink);
  }
  :where(html[data-textbook-dark]) :is(.lean-intro, .lean-module-desc, .license-notice) { color: var(--lean-muted); }
  :where(html[data-textbook-dark]) :is(.lean-group h2, .lean-row-playground:visited) { color: var(--lean-accent); }
  :where(html[data-textbook-dark]) :is(.lean-group h2, .lean-module-row, .lean-module-row:last-child, .lean-download-list li, .license-notice) {
    border-color: var(--lean-border);
  }
  :where(html[data-textbook-dark]) :is(.lean-module-row:hover, .lean-edition-pill:hover, .lean-edition-pill:focus-visible,
      .lean-module-meta a.lean-ch-pill:hover, .lean-module-meta a.lean-ch-pill:focus-visible,
      .lean-row-playground:hover, .lean-row-playground:focus-visible) {
    background: var(--lean-hover);
    color: var(--lean-accent);
  }
  :where(html[data-textbook-dark]) code span:target { color: #fff3bb; background: #493b18; }
}
""".lstrip()


def discover_lean_modules(book_dir, lean_module=LEAN_MODULE, source_dirs=None, excluded_dirs=None):
    """Discover Lean formalization files under verso/<lean_module> and return (modules, titles)."""
    base = Path(book_dir)
    if not base.is_dir():
        return {}, {}
    excluded = set(DEFAULT_EXCLUDED_DIRS if excluded_dirs is None else excluded_dirs)
    if source_dirs:
        subdirs = [base / name for name in source_dirs if (base / name).is_dir()]
    else:
        subdirs = [
            p for p in sorted(base.iterdir())
            if p.is_dir() and p.name not in excluded and not p.name.startswith(".")
        ]
    modules = {}
    titles = {}
    seen_stems = set()
    for subdir in subdirs:
        for lean_file in sorted(subdir.rglob("*.lean")):
            parts = lean_file.relative_to(base).with_suffix("").parts
            key = lean_file.stem if lean_file.stem not in seen_stems else ".".join(parts)
            seen_stems.add(lean_file.stem)
            modules[key] = lean_file.read_text(encoding="utf-8")
            titles[key] = f"{lean_module}.{'.'.join(parts)}"
    return modules, titles


def render_document(title, content, *, book_title=LEAN_MODULE, is_index=False, heading_html=None):
    trail = (
        '<span class="lean-current">Lean 4 sources</span>'
        if is_index
        else '<a href="index.html">Lean 4 sources</a>'
    )
    h1 = heading_html if heading_html is not None else escape(title)
    page_title = f"Lean 4 sources · {escape(book_title)}" if is_index else f"{escape(title)} · Lean sources"
    theme_sync = (
        '<script>(()=>{try{const d=matchMedia("(prefers-color-scheme: dark)"),'
        'f=matchMedia("(forced-colors: active)"),'
        's=()=>{let m="system";for(const k of["textbook-reader:theme","lean4-compiler-verification-reader:theme","pl-reader:theme"])'
        '{const r=localStorage.getItem(k);if(r!==null){const p=JSON.parse(r);if(["light","dark","system"].includes(p)){m=p;break;}}}'
        'document.documentElement.toggleAttribute("data-textbook-dark",!f.matches&&(m==="dark"||(m==="system"&&d.matches)));};'
        's();d.addEventListener("change",s);f.addEventListener("change",s);addEventListener("storage",s);}catch{}})();</script>'
    )
    return f"""<!doctype html>
<html lang="en" data-book-id="lean4-compiler-verification"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{page_title}</title>{theme_sync}<link rel="stylesheet" href="source.css"></head>
<body><header class="lean-header"><div class="lean-header-inner">
<nav class="lean-nav" aria-label="Breadcrumb"><a class="lean-brand" href="../index.html">{escape(book_title)}</a><span class="lean-sep" aria-hidden="true">/</span>{trail}</nav>
<div class="lean-editions" aria-label="Return to textbook"><a class="lean-edition-pill" href="../index.html">← English book</a><a class="lean-edition-pill" lang="ko" href="../ko/index.html">← 한국어판 목차</a></div>
</div></header>
<main>{"" if is_index else '<p class="lean-mobile-trail"><a href="index.html">Lean 4 sources</a></p>'}<h1>{h1}</h1>{content}</main></body></html>
"""


def render_module_row(name, title, ch_label="", desc_en="", desc_ko=""):
    badge = f'<span class="lean-ch-badge">{escape(ch_label)}</span>' if ch_label else ""
    desc_parts = [p for p in (desc_en, desc_ko) if p]
    desc = (
        f'<span class="lean-module-desc">{" · ".join(escape(p) for p in desc_parts)}</span>'
        if desc_parts
        else ""
    )
    return (
        f'<li class="lean-module-row" data-lean-module="{escape(name, quote=True)}">'
        f'<a class="lean-module-link" href="{escape(name, quote=True)}.html">'
        f'{badge}<span class="lean-module-info"><strong class="lean-module-name">{escape(title)}</strong>{desc}</span>'
        f'</a></li>'
    )


DOWNLOAD_LI_RE = re.compile(
    r'<li\b[^>]*>(?:(?!</li>).)*?<a\b[^>]*\bhref="([^"]+\.lean)"[^>]*\bdownload\b[^>]*>.*?</li>',
    re.S,
)


def extract_download_items(index_html):
    """Extract existing standalone .lean download list items from a pre-existing lean/index.html."""
    items = []
    seen = set()
    for match in DOWNLOAD_LI_RE.finditer(index_html):
        href = match.group(1)
        if href not in seen:
            seen.add(href)
            items.append(match.group(0))
    return items


def render_index_body(modules, titles, module_groups=None, download_items=None):
    intro = (
        '<p class="lean-intro">'
        'Machine-checked Lean 4 modules backing the textbook, grouped by part. '
        '<span lang="ko">교재의 기계 검증된 Lean 4 모듈을 부별로 정리했습니다. 각 모듈을 눌러 증명 코드를 확인할 수 있습니다.</span>'
        '</p>'
    )
    sections = []
    placed = set()
    for group_id, title_en, title_ko, items in (module_groups or ()):
        rows = []
        for item in items:
            name, _ch_num, ch_label, _ch_ko, desc_en, desc_ko = item
            if name in modules:
                rows.append(render_module_row(name, titles[name], ch_label, desc_en, desc_ko))
                placed.add(name)
        if rows:
            sections.append(
                f'<section class="lean-group" id="group-{escape(group_id, quote=True)}">'
                f'<h2>{escape(title_en)} <span class="lean-group-ko" lang="ko">{escape(title_ko)}</span></h2>'
                f'<ul class="lean-module-list">{"".join(rows)}</ul>'
                f'</section>'
            )
    leftovers = [name for name in modules if name not in placed]
    if leftovers:
        rows = [render_module_row(name, titles[name]) for name in leftovers]
        heading_en = "Lean 4 modules" if not sections else "Additional modules"
        heading_ko = "Lean 4 모듈" if not sections else "기타 모듈"
        sections.append(
            '<section class="lean-group" id="group-other">'
            f'<h2>{heading_en} <span class="lean-group-ko" lang="ko">{heading_ko}</span></h2>'
            f'<ul class="lean-module-list">{"".join(rows)}</ul>'
            '</section>'
        )
    if download_items:
        sections.append(
            '<section class="lean-group" id="group-downloads">'
            '<h2>Lean workbook &amp; exercise sheets '
            '<span class="lean-group-ko" lang="ko">연습·과제 시트 다운로드</span></h2>'
            f'<ul class="lean-download-list">{"".join(download_items)}</ul>'
            '</section>'
        )
    return intro + "".join(sections)


def _verify_lean_links(site, targets, will_write_license=False, download_items=None):
    site_resolved = site.resolve()
    lean_dir_resolved = (site / "lean").resolve()
    for item in (download_items or ()):
        match = DOWNLOAD_LI_RE.search(item)
        if not match:
            continue
        raw = unescape(match.group(1))
        path_part, _, frag = raw.partition("#")
        if frag or ".." in Path(path_part).parts or Path(path_part).is_absolute():
            raise ValueError(f"lean/index.html download entry has invalid href: {raw}")
        target_file = (lean_dir_resolved / path_part).resolve()
        if not target_file.is_relative_to(lean_dir_resolved) or not target_file.is_file():
            raise ValueError(
                f"lean/index.html download entry links to a missing Lean file: {raw}"
            )

    pages = []
    for pattern in ("index.html", "*/index.html", "ko/index.html", "ko/*/index.html"):
        pages.extend(sorted(site.glob(pattern)))
    for page in pages:
        for link in re.findall(r'href="(lean/[^"]+)"', page.read_text(encoding="utf-8")):
            raw = unescape(link)
            path_part, _, frag = raw.partition("#")
            if ".." in Path(path_part).parts:
                raise ValueError(f"{page.relative_to(site)} links outside site root: {link}")
            if path_part.endswith(".html"):
                if raw not in targets:
                    raise ValueError(
                        f"{page.relative_to(site)} links to a missing Lean declaration: {link}"
                    )
            else:
                if frag:
                    raise ValueError(
                        f"{page.relative_to(site)} uses unexpected fragment on file link: {link}"
                    )
                if path_part == "lean/LICENSE.txt" and will_write_license:
                    continue
                target_file = (site / path_part).resolve()
                if not target_file.is_relative_to(site_resolved) or not target_file.is_file():
                    raise ValueError(
                        f"{page.relative_to(site)} links to a missing Lean file: {link}"
                    )


def write_grouped_lean_sources(
    site,
    modules,
    titles,
    *,
    book_title=LEAN_MODULE,
    module_groups=None,
    constructor_re=None,
    extra_footer_fn=None,
    license_source=None,
    download_items=None,
    verify_links=True,
):
    """Write grouped lean/index.html, individual lean/<Module>.html pages, and source.css."""
    site = Path(site)
    out = site / "lean"
    will_write_license = license_source is not None and Path(license_source).is_file()

    preserved_downloads = list(download_items) if download_items is not None else []
    existing_index = out / "index.html"
    if download_items is None and existing_index.is_file():
        preserved_downloads = extract_download_items(existing_index.read_text(encoding="utf-8"))

    module_meta = {}
    for group_id, _ten, _tko, items in (module_groups or ()):
        for name, ch_num, ch_en, ch_ko, desc_en, desc_ko in items:
            module_meta[name] = (group_id, ch_num, ch_en, ch_ko, desc_en, desc_ko)

    targets = {"lean/index.html"}
    rendered_pages = {}
    for name, source in modules.items():
        url = f"lean/{name}.html"
        targets.add(url)
        lines = []
        for line in source.splitlines():
            declaration = DECLARATION.match(line) or (constructor_re.match(line) if constructor_re else None)
            if declaration:
                targets.add(f"{url}#{declaration[1]}")
                anchor = escape(declaration[1], quote=True)
                lines.append(f'<span id="{anchor}">{escape(line)}</span>')
            else:
                lines.append(escape(line))
        meta_html = ""
        if name in module_meta:
            _, ch_num, ch_en, ch_ko, desc_en, desc_ko = module_meta[name]
            pills = ""
            if ch_num is not None:
                en_ch_href = f"../chapter-{ch_num:02d}/index.html"
                ko_ch_href = f"../ko/chapter-{ch_num:02d}/index.html"
                pills = (
                    f'<a class="lean-ch-pill" href="{en_ch_href}">← {escape(ch_en)}</a>'
                    f'<a class="lean-ch-pill" lang="ko" href="{ko_ch_href}">← {escape(ch_ko)}</a>'
                )
            desc_html = f'<span>{escape(desc_en)} <span lang="ko">· {escape(desc_ko)}</span></span>'
            meta_html = f'<p class="lean-module-meta">{pills}{desc_html}</p>'
        listing = meta_html + "<pre><code>" + "\n".join(lines) + "\n</code></pre>"
        if extra_footer_fn is not None:
            listing += extra_footer_fn(name) or ""
        rendered_pages[f"{name}.html"] = render_document(
            titles[name], listing, book_title=book_title
        )

    index_heading = 'Lean 4 sources <span class="lean-title-ko" lang="ko">· 형식화 소스</span>'
    rendered_pages["index.html"] = render_document(
        "Lean 4 sources",
        render_index_body(
            modules,
            titles,
            module_groups=module_groups,
            download_items=preserved_downloads,
        ),
        book_title=book_title,
        is_index=True,
        heading_html=index_heading,
    )

    # Verify links before committing output so existing lean/index.html stays intact on error.
    if verify_links:
        _verify_lean_links(
            site,
            targets,
            will_write_license=will_write_license,
            download_items=preserved_downloads,
        )

    out.mkdir(parents=True, exist_ok=True)
    (out / "source.css").write_text(SOURCE_CSS, encoding="utf-8")
    if will_write_license:
        shutil.copyfile(license_source, out / "LICENSE.txt")
    for filename, html_body in rendered_pages.items():
        (out / filename).write_text(html_body, encoding="utf-8")

    return targets
