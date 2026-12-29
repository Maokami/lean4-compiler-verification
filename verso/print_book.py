# /// script
# requires-python = ">=3.11"
# dependencies = ["playwright==1.65.2", "pypdf==7.1.1"]
# ///
"""Print the rendered bilingual Verso site with Chromium.

Use uv run verso/print_book.py --help for volume and smoke options.
"""
import argparse
from contextlib import contextmanager
from dataclasses import dataclass
from functools import partial
from hashlib import sha256
from html import escape
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from io import BytesIO
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Thread
from urllib.parse import parse_qs, unquote, urlsplit

from book_lean import CHAPTERS
from editions import PREFACE, chapter_link, is_part_intro, units

ROOT = Path(__file__).resolve().parent
PUBLIC_SITE = "https://maokami.github.io/lean4-compiler-verification"
VOLUMES = ("full", "part1", "part2", "part3")
TRANSLATION_NOTICE = "이 장의 한국어 번역은 원문 개정을 반영해 갱신 대기 중이므로 최신 영문 본문을 수록합니다."

CSS = """
@font-face {
  font-family: Pretendard;
  src: url('/static/fonts/PretendardVariable.woff2') format('woff2');
  font-weight: 100 900;
}
@font-face {
  font-family: JuliaMono;
  src: url('/static/fonts/JuliaMono-Regular.woff2') format('woff2');
}
:root {color-scheme:light;}
@page {
  size: A4; margin: 18mm 21mm 19mm;
  @bottom-left {content: 'Lean 4 and Compiler Verification'; font: 8pt Pretendard, "Noto Sans CJK KR", sans-serif; color: #475569;}
  @bottom-right {content: counter(page); font: 9pt Pretendard, "Noto Sans CJK KR", sans-serif; color: #253650;}
}
html, body {padding:0!important; margin:0!important; height:auto!important;
  display:block!important; position:static!important; overflow:visible!important;
  min-width:0!important; background:white!important;}
body {width:168mm!important; max-width:168mm!important; color:#18202b;
  font: 11pt/1.49 Georgia, 'Noto Serif', 'Liberation Serif', 'Noto Serif CJK KR', serif!important;}
.print-chapter, .print-front {margin:0; padding:0; width:100%; max-width:none;
  display:block; position:static;}
.print-chapter + .print-chapter, .print-front + .print-chapter,
.print-front + .print-front {break-before:page;}
.print-chapter section {margin:0; padding:0; max-width:none;}
.print-chapter p, .print-front p {font:inherit; margin:0 0 8pt; orphans:3; widows:3;
  text-indent:0!important; color:inherit;}
.print-chapter h1, .print-chapter h2, .print-chapter h3, .print-front h1, .print-front h2 {
  display:block; font-family:Pretendard, 'Noto Sans CJK KR', sans-serif; text-wrap:balance;
  break-after:avoid-page; color:#142c3d; line-height:1.17; border:0;
  padding:0; margin:15pt 0 7pt;}
.print-chapter h1, .print-front h1 {font-size:26pt; margin:0 0 13pt;}
.print-chapter h2, .print-front h2 {font-size:17pt;}
.print-chapter h3 {font-size:13pt;}
.print-chapter .chapter-no, .print-front .chapter-no {
  font:700 10pt/1.1 Pretendard, "Noto Sans CJK KR", sans-serif; color:#435d6e; margin:0 0 7pt;
  break-after:avoid-page;}
.print-chapter pre, .print-chapter code.hl.lean.block, .print-chapter pre code {
  white-space:pre-wrap!important; overflow-wrap:anywhere!important;
  tab-size:3; max-width:100%!important; height:auto!important; overflow:visible!important;}
.print-chapter pre, .print-chapter code.hl.lean.block {
  display:block; box-sizing:border-box; background:#f1f4f6!important;
  padding:6pt 8pt!important; margin:5pt 0 9pt!important; border:0!important;
  box-decoration-break:clone; border-left:2pt solid #8596a0!important;}
.print-chapter pre code.hl.lean.block {margin:0!important; padding:0!important;
  border:0!important;}
.print-chapter code:not(.math), .print-chapter pre {
  font-family:JuliaMono, 'DejaVu Sans Mono', 'Noto Sans CJK KR', monospace!important;
  font-size:8.7pt; line-height:1.44; overflow-wrap:anywhere;}
.print-chapter code:not(.math) {white-space:normal;}
.print-chapter pre code:not(.math) {white-space:pre-wrap;}
.print-chapter .tactic::after, .print-chapter .tactic label::after {content:none!important;}
.print-chapter .hl .tactic, .print-chapter .hl .tactic > * {display:inline;}
.print-chapter .tactic-state, .print-chapter input, .print-chapter .permalink-widget,
.print-chapter .split-toc, .print-chapter .section-toc,
.print-chapter nav {display:none!important;}
.print-chapter code.math {font:inherit; background:transparent!important;
  padding:0!important; border:0!important; color:inherit;}
.print-chapter code.math.display {display:block; width:100%; overflow:visible!important;
  margin:8pt 0; text-align:center; break-inside:avoid-page;}
.print-chapter .katex-display {margin:0!important; overflow:visible!important;}
.print-chapter .katex-display > .katex {display:inline-block;}
.print-chapter .katex {font-size:1.03em;}
.print-chapter ul, .print-chapter ol {padding-left:22pt; margin:4pt 0 8pt;}
.print-chapter li {margin:0 0 3pt;}
.print-chapter table {border-collapse:collapse; width:100%; font-size:.94em;}
.print-chapter table td, .print-chapter table th {padding:3pt 5pt; vertical-align:top;}
.print-chapter tr, .print-chapter figure, .print-chapter h1, .print-chapter h2 {break-inside:avoid;}
.print-chapter a, .print-front a {color:#27475a; text-decoration:underline;
  text-decoration-thickness:.4pt; overflow-wrap:anywhere;}
.print-chapter a:not([href]) {color:inherit; text-decoration:none;}
.print-front .contents {list-style:none; margin:12pt 0 0; padding:0;}
.print-front .contents li {break-inside:avoid; margin:0; padding:3pt 0; border-bottom:.4pt solid #d3dadc;}
.print-front .contents a {display:flex; gap:9pt; text-decoration:none; color:inherit;}
.print-front .contents .chapter-index {min-width:15pt; color:#466373;}
.print-front .contents .folio {margin-left:auto; flex:0 0 5ch; text-align:right; font-variant-numeric:tabular-nums; color:#466373;}
.print-contents h2 {break-after:avoid-page;}
.print-chapter img, .print-chapter svg, .print-front img, .print-front svg {
  max-width:100%!important;
}
.print-chapter p.print-translation-notice {
  font-size:9pt; border-left:2pt solid #8596a0; padding-left:7pt; break-after:avoid;
}
.print-section-destination {position:absolute; display:inline-block; width:1px; height:1px;}
"""

EXTRACT = r"""
({key, label, cover, notice}) => {
  const original = document.querySelector(cover ? 'main .titlepage' : 'main section');
  if (!original) throw Error('Missing printable body: ' + location.pathname);
  const article = document.createElement(cover ? 'section' : 'article');
  article.className = cover ? 'print-front' : 'print-chapter';
  article.id = 'print-' + key;
  article.append(original.cloneNode(true));
  if (notice) {
    article.lang = 'en';
    const banner = document.createElement('p');
    banner.className = 'print-translation-notice';
    banner.lang = 'ko';
    banner.textContent = notice;
    article.prepend(banner);
  }
  article.querySelectorAll(
    '.study-inline,.study,.reader-feedback,.workbook,.lean-lab,.seminar-links,.permalink-widget,.passage-picker,' +
    '.chapter-print-actions,.tactic-state,.tactic-toggle,.split-toc,.section-toc,.course-toc,' +
    '.reader-notes,.term-popover,.edition-switch,.workbook-actions,.reader-tools,.reader-resume,nav,input,script'
  ).forEach(el => el.remove());
  for (const details of article.querySelectorAll('details')) details.open = true;

  const heading = article.querySelector('h1');
  if (!heading) throw Error('Missing printable heading: ' + location.pathname);
  if (label) {
    const number = document.createElement('p');
    number.className = 'chapter-no';
    number.textContent = label;
    heading.before(number);
  }

  const ids = Object.create(null);
  for (const [index, el] of Array.from(article.querySelectorAll('[id]')).entries()) {
    const originalId = el.id;
    el.id = article.id + '-id-' + index;
    ids[originalId] ??= el.id;
  }
  const idReferences = new Set([
    'aria-labelledby', 'aria-describedby', 'aria-controls', 'aria-details', 'aria-owns',
    'aria-activedescendant', 'aria-errormessage', 'for', 'headers', 'list'
  ]);
  const rebase = value => new URL(value, document.baseURI).href;
  const svgRefs = value => value.replace(
    /url\(\s*['"]?#([^)'"]+)['"]?\s*\)/g,
    (match, id) => ids[id] ? 'url(#' + ids[id] + ')' : match
  );
  for (const el of article.querySelectorAll('*')) {
    for (const attr of el.attributes) {
      if (idReferences.has(attr.name)) {
        attr.value = attr.value.split(/\s+/).map(id => ids[id] || id).join(' ');
      } else if (['href', 'xlink:href'].includes(attr.name) && el.localName !== 'a') {
        const value = attr.value;
        attr.value = value.startsWith('#') ? '#' + (ids[value.slice(1)] || value.slice(1)) : rebase(value);
      } else if (['src', 'poster'].includes(attr.name)) {
        attr.value = rebase(attr.value);
      } else if (attr.name !== 'href') {
        attr.value = svgRefs(attr.value);
      }
    }
  }
  for (const style of article.querySelectorAll('svg style')) style.textContent = svgRefs(style.textContent);

  const links = Array.from(article.querySelectorAll('a[href]'), a => {
    const href = a.getAttribute('href');
    return href.startsWith('#') ? new URL(href, location.href).href : rebase(href);
  });
  const sections = Array.from(article.querySelectorAll('h2'), (section, index) => {
    section.id ||= article.id + '-section-' + index;
    const title = section.textContent.trim();
    const link = document.createElement('a');
    link.href = '#' + section.id;
    link.className = 'print-section-destination';
    link.setAttribute('aria-hidden', 'true');
    link.tabIndex = -1;
    section.append(link);
    return [title, section.id];
  });
  return {
    title: heading.textContent.trim(),
    markup: article.outerHTML,
    ids,
    links,
    sections,
    styles: Array.from(document.querySelectorAll('link[rel=stylesheet]'), el => el.href)
  };
}
"""

FIT = """
async () => {
  await document.fonts.ready;
  for (const math of document.querySelectorAll('.math.display .katex-display > .katex, .af-math .katex-display > .katex')) {
    const container = math.closest('.math.display, .af-math');
    const ratio = container.clientWidth / math.getBoundingClientRect().width;
    if (ratio < .99) math.style.fontSize = (ratio * .98) + 'em';
  }
  await document.fonts.ready;
  for (const svg of document.querySelectorAll('.print-chapter svg')) {
    const bounds = svg.getBoundingClientRect();
    if (bounds.height <= 0 || bounds.width > svg.closest('article').clientWidth + 1) {
      throw Error('Invalid print SVG size in ' + svg.closest('article').id);
    }
  }
}
"""


@dataclass(frozen=True)
class Source:
    path: str
    key: str
    label: str = ""
    fallback_path: str | None = None

    @property
    def anchor(self):
        return "print-" + self.key


@dataclass(frozen=True)
class Article:
    source: Source
    title: str
    markup: str
    ids: dict[str, str]
    links: list[str]
    sections: list[tuple[str, str]]
    styles: list[str]
    fallback: bool = False


def publication_groups(volume, ko, smoke=None):
    """Return ordered part headings and their printable source pages."""
    prefix = "/ko/" if ko else "/"

    def source(unit):
        if isinstance(unit, int):
            slug = f"chapter-{unit:02}"
            label = f"{unit}장" if ko else f"Chapter {unit}"
            fallback = "/" + chapter_link(unit) if ko else None
            return Source(prefix + chapter_link(unit), slug, label, fallback)
        if unit == PREFACE or is_part_intro(unit) or unit == "glossary":
            fallback = f"/{unit}/index.html" if ko else None
            return Source(f"{prefix}{unit}/index.html", str(unit), "", fallback)
        return Source(f"{prefix}{unit}/index.html", str(unit))

    groups = []
    # units() yields: 0=Getting Started (preface, 0), 1=Part 1, 2=Part 2, 3=Part 3
    for idx, (_, _, korean, english, members) in enumerate(units()):
        if smoke is not None and smoke not in members:
            continue
        if smoke is None:
            if volume == "full":
                pass
            elif idx == 0 or volume != f"part{idx}":
                continue
        selected = [smoke] if smoke is not None else list(members)
        groups.append((korean if ko else english, [source(unit) for unit in selected]))
    if volume == "full" and smoke is None:
        groups.append((
            "참조 자료" if ko else "Reference materials",
            [source("glossary")],
        ))
    return groups


def canonical_path(path):
    if path.endswith("/index.html"):
        return path
    return path.rstrip("/") + "/index.html"


def print_link(href, base, articles):
    """Map a resolved site link to an included anchor or its published URL."""
    url = urlsplit(href)
    path = url.path
    public = urlsplit(PUBLIC_SITE)
    if (url.scheme, url.netloc) == (public.scheme, public.netloc):
        if path != public.path and not path.startswith(public.path + "/"):
            return href
        path = path.removeprefix(public.path) or "/"
    elif (url.scheme, url.netloc) != ("http", urlsplit(base).netloc):
        return href
    fragment = unquote(url.fragment)
    target = articles.get(canonical_path(path))
    if target is not None and not url.query and (not fragment or fragment in target.ids):
        return "#" + (target.ids[fragment] if fragment else target.source.anchor)
    if path.rstrip("/") in ("/find", "/ko/find"):
        query = parse_qs(url.query)
        if query.get("domain") == ["Verso.Genre.Manual.section"]:
            name = query.get("name", [""])[0]
            local = [item.ids[name] for item in articles.values() if name in item.ids]
            if len(local) == 1:
                return "#" + local[0]
    return PUBLIC_SITE + path + (f"?{url.query}" if url.query else "") + (
        f"#{url.fragment}" if url.fragment else ""
    )


def contents(groups, folios, ko):
    blocks = [f'<section class="print-front print-contents"><h1>{"차례" if ko else "Contents"}</h1>']
    for heading, articles in groups:
        blocks.append(f'<h2>{escape(heading)}</h2><ol class="contents">')
        for article in articles:
            anchor = article.source.anchor
            folio = folios.get(anchor, "0000")
            blocks.append(f'<li><a href="#{anchor}">{escape(article.title)}'
                          f'<span class="folio">{folio}</span></a></li>')
        blocks.append("</ol>")
    return "".join(blocks) + "</section>"


def destination(reader, anchor):
    item = reader.named_destinations.get("/" + anchor)
    if item is None:
        raise ValueError(f"Missing PDF destination {anchor}")
    return item


def page_numbers(reader, groups):
    return {
        article.source.anchor: reader.get_destination_page_number(
            destination(reader, article.source.anchor)
        ) + 1
        for _, articles in groups
        for article in articles
    }


def add_outline(writer, reader, groups):
    from pypdf.generic import Fit

    def bookmark(title, anchor, parent=None):
        item = destination(reader, anchor)
        return writer.add_outline_item(
            title=title, page_number=reader.get_destination_page_number(item), parent=parent,
            fit=Fit.xyz(left=item.left, top=item.top, zoom=0),
        )

    for title, articles in groups:
        part = bookmark(title, articles[0].source.anchor)
        for article in articles:
            chapter = bookmark(article.title, article.source.anchor, part)
            for sec_title, anchor in article.sections:
                bookmark(sec_title, anchor, chapter)


class QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, format, *args):
        pass


@contextmanager
def serve(site):
    handler = partial(QuietHandler, directory=site)
    with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
        Thread(target=server.serve_forever, daemon=True).start()
        try:
            yield f"http://127.0.0.1:{server.server_port}"
        finally:
            server.shutdown()


def load_article(page, base, source, cover=False):
    response = page.goto(base + source.path, wait_until="load")
    fallback = False
    if source.fallback_path and response is not None:
        fallback = response.status == 404 or (
            response.ok and page.title() in ("번역 갱신 대기", "번역 대기")
            and page.evaluate("url => document.querySelector('a#original')?.href === url",
                              base + source.fallback_path)
        )
        if fallback:
            response = page.goto(base + source.fallback_path, wait_until="load")
    if response is None or not response.ok:
        raise ValueError(f"Missing rendered site page: {response.url if response else source.path}")
    result = page.evaluate(EXTRACT, {
        "key": source.key, "label": source.label, "cover": cover,
        "notice": TRANSLATION_NOTICE if fallback else "",
    })
    if page.locator("main .katex-error").count():
        errors = page.locator("main .katex-error").all_text_contents()
        raise ValueError(f"Unrendered math in {source.path}: {errors[:3]}")
    unrendered = page.locator("main .math:is(.inline, .display):not(:has(.katex))")
    if unrendered.count():
        raise ValueError(f"Missing KaTeX output in {source.path}")
    return Article(source, fallback=fallback, **result)


def pdf_reader(page):
    from pypdf import PdfReader

    return PdfReader(BytesIO(page.pdf(prefer_css_page_size=True, print_background=True, tagged=False)))


def render_volume(page, base, groups, cover, ko, title, path):
    from pypdf import PdfWriter

    chapters = [article for _, group in groups for article in group]
    articles = [cover, *chapters] if cover else chapters
    by_path = {article.source.path: article for article in articles}
    for article in articles:
        if article.fallback and article.source.fallback_path:
            by_path[article.source.fallback_path] = article
    styles = dict.fromkeys(url for article in articles for url in article.styles)
    head = "".join(f'<link rel="stylesheet" href="{escape(url)}">' for url in styles)
    head += f'<style>{CSS}</style>'
    if ko:
        head += '<style>@page {@bottom-left {content:"Lean 4와 컴파일러 검증"}}</style>'
    lang = "ko" if ko else "en"
    front = cover.markup if cover else ""
    body = front + contents(groups, {}, ko) + "".join(article.markup for article in chapters)
    page.set_content(f'<!doctype html><html lang="{lang}"><head><meta charset="utf-8">'
                     f'<title>{escape(title)}</title>{head}</head><body>{body}</body></html>',
                     wait_until="load")
    page.evaluate("""
      (links) => {
        const articles = document.querySelectorAll('body > .print-chapter, body > .print-front:not(.print-contents)');
        articles.forEach((article, index) => {
          const anchors = Array.from(article.querySelectorAll('a[href]'))
            .filter(a => !a.classList.contains('print-section-destination'));
          anchors.forEach((link, i) => link.setAttribute('href', links[index][i]));
        });
      }
    """, [[print_link(href, base, by_path) for href in article.links] for article in articles])
    page.evaluate(FIT)

    draft = pdf_reader(page)
    folios = page_numbers(draft, groups)
    page.locator(".print-contents .folio").evaluate_all(
        "(items, folios) => items.forEach((item, i) => item.textContent = folios[i])",
        list(folios.values()),
    )
    reader = pdf_reader(page)
    if page_numbers(reader, groups) != folios or len(reader.pages) != len(draft.pages):
        raise ValueError("Final contents numbers changed the measured pagination")
    writer = PdfWriter(clone_from=reader)
    writer.add_metadata({"/Title": title})
    add_outline(writer, reader, groups)
    writer.write(path)
    print(f"{path.name}: {len(reader.pages)} pages; {next(iter(folios.values())) - 1} front pages; KaTeX errors: 0",
          flush=True)
    return len(reader.pages)


def generate(site, output, chrome, editions, volumes, smoke):
    from playwright.sync_api import sync_playwright

    output.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=output, prefix=".print-") as temp, serve(site) as base, sync_playwright() as api:
        staging = Path(temp)
        browser = api.chromium.launch(executable_path=chrome, args=["--disable-dev-shm-usage"])
        page = browser.new_page(
            viewport={"width": 800, "height": 1100}, color_scheme="light", service_workers="block",
        )
        page.route("**/*", lambda route: route.continue_()
                   if route.request.url.startswith(base + "/") else route.abort())
        page.emulate_media(media="print")
        files = {}
        fallback_units = set()
        for edition in editions:
            ko = edition == "ko"
            title = "Lean 4와 컴파일러 검증" if ko else "Lean 4 and Compiler Verification"
            loaded = {}
            cover = None
            if "full" in volumes and smoke is None:
                home = Source("/ko/index.html" if ko else "/index.html", "home")
                cover = load_article(page, base, home, cover=True)
            for volume in volumes:
                groups = []
                for heading, sources in publication_groups(volume, ko, smoke):
                    chapters = []
                    for source in sources:
                        if source not in loaded:
                            loaded[source] = load_article(page, base, source)
                            if loaded[source].fallback:
                                fallback_units.add(source.key)
                        chapters.append(loaded[source])
                    groups.append((heading, chapters))
                name = f"chapter-{smoke:02}" if smoke is not None else ("book" if volume == "full" else volume)
                path = staging / f"cv-{name}-{edition}.pdf"
                pages = render_volume(page, base, groups, cover if volume == "full" else None, ko, title, path)
                files[path.name] = {"pages": pages, "bytes": path.stat().st_size,
                                    "sha256": sha256(path.read_bytes()).hexdigest()}
        if smoke is None:
            source_commit = json.loads((site / "release.json").read_text())["source_commit"]
            manifest = {"source_commit": source_commit, "files": files,
                        "fallback_units": sorted(fallback_units)}
            (staging / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
        for path in sorted(staging.iterdir(), key=lambda item: item.name == "manifest.json"):
            path.replace(output / path.name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("site", type=Path, default=ROOT / "site", nargs="?")
    parser.add_argument("--output", type=Path, help="Output directory (default: SITE/print)")
    parser.add_argument("--chrome", default=os.environ.get("CHROME_BIN"),
                        help="Chromium executable (default: Playwright's installed browser)")
    parser.add_argument("--edition", choices=("en", "ko", "both"), default="en")
    parser.add_argument("--part", choices=(*VOLUMES, "all"), default="full")
    parser.add_argument("--smoke-chapter", type=int, choices=CHAPTERS, metavar="N")
    args = parser.parse_args()
    editions = ("en", "ko") if args.edition == "both" else (args.edition,)
    volumes = VOLUMES if args.part == "all" else (args.part,)
    if args.smoke_chapter is not None:
        volumes = ("full",)
    generate(args.site.resolve(), (args.output or args.site / "print").resolve(),
             args.chrome, editions, volumes, args.smoke_chapter)


if __name__ == "__main__":
    main()
