"""Render and verify the redesigned chapters kept under redesign/.

The redesign is separate from the public book: its Lean package, manuscripts and exercise sheets live
in redesign/, and nothing here is listed in tools/practice-files.txt or served by tools/release_site.py.

Each chapter is a directory redesign/chNN/ with chapter.json (title, Lean module, numbered statements),
ko.html (manuscript), numbers.py (independent recomputation of the stated values), sheets/ and
answers/. A chapter without chapter.json is not built. redesign/contracts/ChNN.lean states the Lean
declarations other chapters rely on; verify compiles it for every chapter that is present.

    python3 tools/redesign.py verify [--chapter N ...]            # lake build, numbers, quotes, sheets, contracts
    python3 tools/redesign.py render --out DIR [--chapter N ...]  # build pages (fresh directory)
    python3 tools/redesign.py pack --out DIR [--chapter N ...]    # embedded fonts + PDF + mobile width
"""
import argparse
import importlib.util
import json
import re
import shutil
import subprocess
import sys
import tempfile
from html import escape
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from redesign_calc import RedesignError  # noqa: E402

REPO = Path(__file__).resolve().parents[1]
ROOT = REPO / "redesign"
CONTRACTS = ROOT / "contracts"
CORE_AXIOMS = {"propext", "Quot.sound"}
# The same set pilot/check_exercise.py accepts from learners.
SHEET_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = {"core": CORE_AXIOMS, "sheet": SHEET_AXIOMS}
# {{key}} quotes a `-- book:key` snippet of the chapter's modules; {{decl:PATH#name}} quotes a whole
# top-level declaration from a Lean file of the repository (for definitions owned by pilot/ or by
# another chapter); `|stmt` keeps only the statement of a `:= by` proof.
QUOTE = re.compile(r"{{(?:decl:([\w./-]+\.lean)#)?([\w.']+)(?:\|(stmt))?}}")
MARKER = re.compile(r"^-- book:(\w+)\n(.*?)^-- book:end$", re.M | re.S)
REFERENCE = re.compile(r"(정의|정리|보조정리|따름정리) ([1-9])\.(\d+)")
BANNER = ("다섯 장으로 다시 쓴 개편판의 한국어 원고다. 공개 사이트의 현행판(영어 정본 "
          "<code>verso/ToyJaxBook/Ch01–06.lean</code>의 여섯 장)과는 다른 원고이며, 공개 사이트와 실습 ZIP에 들어가지 않는다.")
UNFINISHED = re.compile(r"\b(sorry|sorryAx|admit|axiom)\b")

CSS = """
:root { --serif-math: "RedesignSym", "STIX Two Math", "Latin Modern Math", "Cambria Math", "DejaVu Serif", serif }
body { max-width: 49rem; margin: 2rem auto; padding: 0 1rem; line-height: 1.75; color: #17293c;
font-family: "RedesignKR", "RedesignSym", "Noto Sans CJK KR", "Noto Sans KR", "Apple SD Gothic Neo", "Malgun Gothic", system-ui, sans-serif;
overflow-wrap: anywhere }
pre { padding: .8rem 1rem; background: #eff3f5; line-height: 1.5; font-size: .88rem;
white-space: pre-wrap; overflow-wrap: anywhere; font-family: "RedesignMono", "RedesignKR", "RedesignSym", "DejaVu Sans Mono", "Noto Sans Mono", monospace }
code { background: #eff3f5; padding: 0 .15rem; font-family: "RedesignMono", "RedesignKR", "RedesignSym", "DejaVu Sans Mono", "Noto Sans Mono", monospace;
font-size: .92em; overflow-wrap: anywhere }
pre code { background: none; padding: 0; font-size: inherit }
h1 { font-size: 1.7rem }
h2 { margin-top: 2.4rem; break-after: avoid }
.tw { overflow-x: auto; margin: 1rem 0 }
table { border-collapse: collapse }
th, td { border: 1px solid #b9c6cc; padding: .25rem .6rem; text-align: left; vertical-align: top;
word-break: keep-all; overflow-wrap: break-word }
.m { font-family: var(--serif-math), "RedesignKR", serif }
.rm { font-style: normal }
.def { border-left: .25rem solid #598280; padding-left: 1rem; margin-left: 0 }
.banner { background: #fff4d6; border: 1px solid #d9b95a; padding: .5rem 1rem; font-size: .9rem }
.rules { display: flex; flex-wrap: wrap; gap: 1.5rem 2.5rem; margin: 1rem 0 1.4rem; align-items: flex-end; max-width: 100% }
.ir { display: inline-flex; flex-direction: column; align-items: center; position: relative; max-width: 100%;
padding-right: 2.6rem; font-family: var(--serif-math), "RedesignKR", serif; break-inside: avoid }
.ir .pr { padding: 0 .4rem .2rem; min-height: 1.2rem; text-align: center }
.ir .cn { border-top: 1px solid #17293c; padding: .2rem .4rem 0; text-align: center }
.ir .nm { position: absolute; right: 0; bottom: .35rem; font-size: .8rem;
font-variant: small-caps; font-family: "RedesignKR", system-ui, sans-serif }
.ir .pr .ir { padding-right: 0 }
.ir .pr .ir .nm { position: static; margin-left: .3rem }
.sheet-doc { margin: 1rem 0 }
.sheet-doc p { margin: .5rem 0 }
@media (max-width: 600px) { body { margin: 1rem auto; font-size: .97rem } pre { font-size: .8rem; padding: .6rem } }
@media print {
@page { size: A4; margin: 16mm 15mm }
body { max-width: none; margin: 0; padding: 0; font-size: 10.3pt; line-height: 1.62 }
pre { font-size: 8.4pt; padding: .5rem .7rem; break-inside: avoid-page }
.tw { overflow: visible }
table, .def, .rules { break-inside: avoid }
tr { break-inside: avoid }
h1 { font-size: 18pt } h2 { font-size: 13.5pt; margin-top: 1.6rem }
}
"""


class Chapter:
    """One redesigned chapter, described by redesign/chNN/chapter.json."""

    def __init__(self, directory):
        config = json.loads((directory / "chapter.json").read_text())
        self.dir = directory
        self.number = int(config["number"])
        if directory.name != f"ch{self.number:02d}":
            raise RedesignError(f"{directory.name}/chapter.json says chapter {self.number}")
        self.title = config["title"]
        self.module = config["module"]
        self.namespace = config.get("namespace", self.module)
        self.modules = config["modules"]
        self.audit = config.get("audit", {name: "core" for name in self.modules})
        self.numbered = config["numbered"]
        self.sections = int(config["sections"])
        self.sheets = config.get("sheets", [])
        self.label = config.get("label", "개편판")
        self.banner = config.get("banner", BANNER)
        for label in self.numbered:
            if not re.fullmatch(rf"(정의|정리|보조정리|따름정리) {self.number}\.\d+", label):
                raise RedesignError(f"chapter {self.number}: numbered label {label!r} does not belong to it")

    @property
    def tag(self):
        return f"ch{self.number:02d}"

    @property
    def companion(self):
        return f"{self.module}/Companion.lean"

    def source(self):
        return (self.dir / "ko.html").read_text()

    def numbers(self, source):
        path = self.dir / "numbers.py"
        spec = importlib.util.spec_from_file_location(f"redesign_numbers_{self.tag}", path)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        return module.numbers(source)


def chapters(numbers=None):
    found = {}
    for directory in sorted(ROOT.glob("ch[0-9][0-9]")):
        if (directory / "chapter.json").exists():
            chapter = Chapter(directory)
            found[chapter.number] = chapter
    if numbers:
        missing = sorted(set(numbers) - set(found))
        if missing:
            raise RedesignError(f"no chapter.json for chapter(s) {missing}")
        return [found[n] for n in sorted(set(numbers))]
    return [found[n] for n in sorted(found)]


def chapter(number):
    return chapters([number])[0]


def snippets(ch):
    found = {}
    for module in ch.modules:
        source = (ROOT / ch.module / f"{module}.lean").read_text()
        if UNFINISHED.search(re.sub(r"/-.*?-/", "", source, flags=re.S)):
            raise RedesignError(f"unfinished proof or axiom in {ch.module}/{module}.lean")
        for key, code in MARKER.findall(source):
            if key in found:
                raise RedesignError(f"duplicate snippet {key}")
            found[key] = code.strip("\n")
    return found


DECLARATION = r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(?:def|theorem|lemma|inductive|structure|abbrev|instance|class) {}(?![\w.'])"


def declaration(path, name):
    """The source of a top-level declaration: its first line and every following blank or indented line."""
    file = (REPO / path).resolve()
    if REPO not in file.parents or not file.exists():
        raise RedesignError(f"decl quote outside the repository or missing file: {path}")
    lines = file.read_text().split("\n")
    pattern = re.compile(DECLARATION.format(re.escape(name)))
    starts = [i for i, line in enumerate(lines) if pattern.match(line)]
    if len(starts) != 1:
        raise RedesignError(f"{path}: expected one top-level declaration {name}, found {len(starts)}")
    end = starts[0] + 1
    while end < len(lines) and (not lines[end].strip() or lines[end][0].isspace()):
        end += 1
    text = "\n".join(lines[starts[0]:end]).rstrip()
    if UNFINISHED.search(text):
        raise RedesignError(f"{path}#{name} is unfinished")
    return text


def _rule(match):
    parts = [part.strip() for part in re.split(r"\s*\|\s*", match[1])]
    if len(parts) != 3:
        raise RedesignError(f"rule macro needs name | premise | conclusion: {match[0]}")
    name, premise, conclusion = parts
    return (f'<span class="ir"><span class="pr">{premise}</span>'
            f'<span class="cn">{conclusion}</span><span class="nm">{name}</span></span>')


def math(text):
    text = escape(text, quote=False)
    text = re.sub(r"\\mathrm\{([^{}]*)\}", r'<span class="rm">\1</span>', text)
    text = text.replace("\\ ", "&nbsp;").replace("\\,", "&thinsp;").replace("\\mid", "|")
    text = re.sub(r"([_^])\{([^{}]*)\}", lambda m: f"<{'sub' if m[1] == '_' else 'sup'}>{m[2]}</{'sub' if m[1] == '_' else 'sup'}>", text)
    text = re.sub(r"_(\w)", r"<sub>\1</sub>", text)
    return f'<span class="m">{text}</span>'


def render_body(source, code, companion="Redesign03/Companion.lean"):
    """Expand quotations, rule macros and inline math in a manuscript fragment."""
    unknown = sorted({m[1] for m in QUOTE.findall(source) if not m[0]} - set(code))
    if unknown:
        raise RedesignError(f"quotations without a Lean snippet: {unknown}")

    def quote(match):
        path, key, statement = match[1], match[2], match[3]
        text = declaration(path, key) if path else code[key]
        if statement:
            cut = text.find(":= by")
            if cut < 0:
                raise RedesignError(f"{key}: statement quotation needs a ':= by' proof to elide")
            text = text[:cut + len(":= by")] + f"\n  -- 증명은 {path or companion}"
        return "<pre><code>" + escape(text) + "</code></pre>"

    body = QUOTE.sub(quote, source)
    previous = None
    while previous != body:
        previous = body
        body = re.sub(r"\[\[rule ([^\[\]]*)\]\]", _rule, body)
    if "[[rule" in body:
        raise RedesignError("unbalanced rule macro")
    # math is processed outside <pre> blocks only
    pieces = re.split(r"(<pre>.*?</pre>)", body, flags=re.S)
    for i in range(0, len(pieces), 2):
        for formula in re.findall(r"\$([^$]+)\$", pieces[i]):
            if re.search(r"&(?:lt|gt|amp|#\d+);", formula):
                raise RedesignError(f"write < > & directly inside $…$ (they are escaped once when rendering): {formula}")
        pieces[i] = re.sub(r"\$([^$]+)\$", lambda m: math(m[1]), pieces[i])
    return "".join(pieces)


def wrap_tables(body):
    return re.sub(r"(<table>.*?</table>)", r'<div class="tw">\1</div>', body, flags=re.S)


def page(title, body, *, banner="", extra_nav=""):
    note = f'<p class="banner">{banner}</p>' if banner else ""
    return (f'<!doctype html>\n<html lang="ko"><meta charset="utf-8">\n'
            f'<meta name="viewport" content="width=device-width, initial-scale=1">\n'
            f"<title>{escape(title)}</title>\n<style>{CSS}</style>\n<main>{note}{extra_nav}\n{wrap_tables(body)}\n</main></html>\n")


def prose(text):
    """Lightweight markup of a Lean doc comment: **bold**, `code`, blank-line paragraphs, ## headings."""
    out = []
    for block in re.split(r"\n\s*\n", text.strip()):
        block = block.strip()
        if not block:
            continue
        heading = re.match(r"(#+) (.*)", block)
        html = escape(block, quote=False)
        html = re.sub(r"`([^`]+)`", r"<code>\1</code>", html)
        html = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", html)
        if heading and "\n" not in block:
            level = min(len(heading[1]) + 0, 3)
            title = html[len(heading[1]) + 1:]
            out.append(f"<h{level}>{title}</h{level}>")
        else:
            parts = html.split("\n")
            if heading:
                level = min(len(heading[1]), 3)
                out.append(f"<h{level}>{parts[0][len(heading[1]) + 1:]}</h{level}>")
                parts = parts[1:]
            if parts:
                out.append("<p>" + "<br>".join(parts) + "</p>")
    return '<div class="sheet-doc">' + "\n".join(out) + "</div>"


def sheet_body(lean):
    """Split a Lean sheet into prose (doc comments) and code so that nothing needs horizontal scrolling."""
    out, position = [], 0
    for match in re.finditer(r"/-[-!](.*?)-/", lean, flags=re.S):
        code = lean[position:match.start()].strip("\n")
        if code.strip():
            out.append(f"<pre><code>{escape(code)}</code></pre>")
        out.append(prose(match[1]))
        position = match.end()
    tail = lean[position:].strip("\n")
    if tail.strip():
        out.append(f"<pre><code>{escape(tail)}</code></pre>")
    return "\n".join(out)


def sheet_page(ch, kind, name, lean):
    label = {"sheets": "시트", "answers": "풀이"}[kind]
    other = "answers" if kind == "sheets" else "sheets"
    other_label = {"sheets": "시트", "answers": "풀이"}[other]
    nav = (f'<nav><a href="../ko.html">제{ch.number}장 본문</a> · '
           f'<a href="../{other}/{name}.html">{name} {other_label}</a></nav>')
    return page(f"제{ch.number}장 {name} {label} ({ch.label})", sheet_body(lean), banner=ch.banner, extra_nav=nav)


def check_numbering(source, ch):
    positions = []
    for label in ch.numbered:
        found = [m.start() for m in re.finditer(rf"<strong>{re.escape(label)} ", source)]
        if len(found) != 1:
            raise RedesignError(f"{label} must appear exactly once as a bold heading, found {len(found)}")
        positions.append(found[0])
    if positions != sorted(positions):
        raise RedesignError("numbered statements are out of order")
    for number in range(1, ch.sections + 1):
        if len(re.findall(rf"<h2>{ch.number}\.{number} ", source)) != 1:
            raise RedesignError(f"section {ch.number}.{number} heading missing or duplicated")


def check_unused_snippets(source, code):
    unused = sorted(set(code) - {m[1] for m in QUOTE.findall(source) if not m[0]})
    if unused:
        raise RedesignError(f"Lean snippets never quoted by the manuscript: {unused}")


def check_references(present):
    """Every '정리 N.k' a chapter cites must be a numbered statement of chapter N when N is present.

    Returns the citations of absent chapters, which the integration has to resolve later.
    """
    labels = {ch.number: set(ch.numbered) for ch in present}
    unresolved = {}
    for ch in present:
        for kind, number, index in REFERENCE.findall(ch.source()):
            label = f"{kind} {number}.{index}"
            target = int(number)
            if target in labels:
                if label not in labels[target]:
                    raise RedesignError(f"chapter {ch.number} cites {label}, which chapter {target} does not number")
            else:
                unresolved.setdefault(label, set()).add(ch.number)
    return unresolved


def nav(ch, present):
    numbers = [c.number for c in present]
    index = numbers.index(ch.number)
    links = ['<a href="../index.html">목차</a>']
    if index > 0:
        links.append(f'<a href="../ch{numbers[index - 1]:02d}/ko.html">← 제{numbers[index - 1]}장</a>')
    if index + 1 < len(numbers):
        links.append(f'<a href="../ch{numbers[index + 1]:02d}/ko.html">제{numbers[index + 1]}장 →</a>')
    return "<nav>" + " · ".join(links) + "</nav>"


def render(out, *, embed=None, numbers=None):
    present = chapters(numbers)
    if not present:
        raise RedesignError("no chapter has a chapter.json")
    if out.exists():
        raise RedesignError(f"choose a fresh output directory: {out}")
    pages = {}
    rows = []
    for ch in present:
        source = ch.source()
        code = snippets(ch)
        check_numbering(source, ch)
        check_unused_snippets(source, code)
        body = render_body(source, code, ch.companion)
        body = re.sub(r'href="sheets/(\w+)\.lean"', r'href="sheets/\1.html"', body)
        title = f"제{ch.number}장 · {ch.title} ({ch.label})"
        pages[out / ch.tag / "ko.html"] = page(title, body, banner=ch.banner, extra_nav=nav(ch, present))
        for kind in ("sheets", "answers"):
            for name in ch.sheets:
                lean = (ch.dir / kind / f"{name}.lean").read_text()
                pages[out / ch.tag / kind / f"{name}.html"] = sheet_page(ch, kind, name, lean)
        sheets = " · ".join(f'<a href="{ch.tag}/sheets/{name}.html">{name}</a>' for name in ch.sheets)
        rows.append(f'<li><a href="{ch.tag}/ko.html">제{ch.number}장 · {escape(ch.title)}</a>'
                    + (f" — {sheets}" if sheets else "") + "</li>")
    pages[out / "index.html"] = page("Toy JAX 개편판 목차", "<h1>Toy JAX 개편판</h1>\n<ul>\n" + "\n".join(rows) + "\n</ul>")
    for path, html in pages.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(embed(html) if embed else html)
    return out


# ---------------------------------------------------------------- Lean runs

def tool(name):
    return shutil.which(name) or str(Path.home() / ".elan/bin" / name)


def lean(args, *, cwd=ROOT, check=True):
    result = subprocess.run([tool("lake"), *args], cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if check and result.returncode:
        raise RedesignError(f"lake {' '.join(args)} failed:\n{result.stdout}")
    return result


def strip_comments(source):
    return re.sub(r"/-.*?-/", "", source, flags=re.S)


SORRY = re.compile(r"(?<!`)\bsorry\b(?!`)")


def squash(source):
    return re.sub(r"\s+", " ", strip_comments(source)).strip()


def fills(starter, answer):
    """Return the text that replaces each `sorry` of the starter, or fail if the files differ elsewhere.

    The answer must equal the starter with every `sorry` replaced by a non-empty fill; block comments
    (`/- … -/`) are ignored on both sides so that answers may add commentary.
    """
    parts = SORRY.split(squash(starter))
    text = squash(answer)
    if not text.startswith(parts[0]):
        raise RedesignError("answer does not start like the starter")
    position = len(parts[0])
    found = []
    for index, part in enumerate(parts[1:], start=1):
        if index == len(parts) - 1:
            if not text.endswith(part) or len(text) - len(part) < position:
                raise RedesignError("answer does not end like the starter")
            fill = text[position:len(text) - len(part)]
        else:
            cut = text.find(part, position + 1)
            if cut < 0:
                raise RedesignError("answer is missing a fixed part of the starter")
            fill = text[position:cut]
        if not fill.strip():
            raise RedesignError("an answer left a sorry slot empty")
        found.append(fill.strip())
        position += len(fill) + len(part)
    return found


def axioms_of(source, names, allowed=SHEET_AXIOMS, imports="", namespace="Redesign03"):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "Axioms.lean"
        path.write_text(imports + source + "\n" + "\n".join(f"#print axioms {namespace}.{n}" for n in names) + "\n")
        result = lean(["env", "lean", str(path)])
    reports = {}
    for name in names:
        matches = [line for line in result.stdout.splitlines() if f"'{namespace}.{name}'" in line]
        if len(matches) != 1:
            raise RedesignError(f"missing axiom report for {name}")
        reports[name] = matches[0]
        listed = re.search(r"\[(.*)\]", matches[0])
        used = set(listed[1].split(", ")) if listed else set()
        if "does not depend on any axioms" not in matches[0] and not used <= allowed:
            raise RedesignError(f"unapproved axioms for {name}: {matches[0]}")
    return reports


def theorem_names(source):
    return re.findall(r"^theorem ([\w.]+)", strip_comments(source), re.M)


def build_imports(*texts):
    """Build every chapter library a Lean file imports, so that a single chapter verifies on a fresh checkout."""
    libraries = sorted({m[1] for text in texts for m in re.finditer(r"^import (Redesign\d\d)\b", text, re.M)})
    if libraries:
        lean(["build", *libraries])
    return libraries


def check_sheet(ch, name, *, starter=None, answer=None):
    starter_text = starter if starter is not None else (ch.dir / "sheets" / f"{name}.lean").read_text()
    answer_text = answer if answer is not None else (ch.dir / "answers" / f"{name}.lean").read_text()
    build_imports(starter_text, answer_text)
    with tempfile.TemporaryDirectory() as work:
        paths = {}
        for label, text in (("starter", starter_text), ("answer", answer_text)):
            paths[label] = Path(work) / f"{label}.lean"
            paths[label].write_text(text)
        start = lean(["env", "lean", str(paths["starter"])], check=False)
        if start.returncode or "error" in start.stdout:
            raise RedesignError(f"{name} starter does not compile cleanly (sorry warnings only):\n{start.stdout}")
        slots = len(SORRY.findall(squash(starter_text)))
        if "declaration uses `sorry`" not in start.stdout:
            raise RedesignError(f"{name} starter has no sorry")
        done = lean(["env", "lean", str(paths["answer"])], check=False)
        if done.returncode or done.stdout.strip():
            raise RedesignError(f"{name} answer must compile without messages:\n{done.stdout}")
    replaced = fills(starter_text, answer_text)
    reports = axioms_of(answer_text, theorem_names(answer_text), namespace=ch.namespace)
    return len(replaced), slots, reports


def audit_modules(ch):
    """Every theorem of the chapter modules, with the axioms it depends on."""
    audited = {}
    for module, kind in ch.audit.items():
        names = theorem_names((ROOT / ch.module / f"{module}.lean").read_text())
        names = [n for n in names if not n.startswith("_")]
        header = f"import {ch.module}.{module}\n"
        audited[module] = axioms_of("", names, AUDIT[kind], header, ch.namespace)
    return audited


def check_contract(ch):
    """Compile redesign/contracts/ChNN*.lean: the declarations other chapters import from this one."""
    paths = sorted(CONTRACTS.glob(f"Ch{ch.number:02d}*.lean"))
    if not paths:
        return None
    checks = 0
    for path in paths:
        build_imports(path.read_text())
        result = lean(["env", "lean", str(path)], check=False)
        if result.returncode or "error" in result.stdout:
            raise RedesignError(f"chapter {ch.number} breaks its contract {path.relative_to(REPO)}:\n{result.stdout}")
        checks += len(re.findall(r"^(?:example|#check)\b", path.read_text(), re.M))
    return checks


def verify_inputs(ch):
    """Quotations, numbering and recomputed numbers; returns (snippets, number of values)."""
    source = ch.source()
    code = snippets(ch)
    check_numbering(source, ch)
    check_unused_snippets(source, code)
    return code, ch.numbers(source)


def verify(numbers=None):
    present = chapters(numbers)
    if not present:
        raise RedesignError("no chapter has a chapter.json")
    lean(["build", *(ch.module for ch in present)])
    with tempfile.TemporaryDirectory() as work:
        out = render(Path(work) / "pages", numbers=numbers)
        for ch in present:
            text = (out / ch.tag / "ko.html").read_text()
            for leftover in ("{{", "[[rule", "$"):
                if leftover in text:
                    raise RedesignError(f"chapter {ch.number}: rendered page still contains {leftover!r}")
    for ch in present:
        code, stated = verify_inputs(ch)
        print(f"chapter {ch.number} manuscript: {len(code)} Lean snippets quoted, {stated} recomputed values found, numbering ok")
        audited = audit_modules(ch)
        print(f"chapter {ch.number} modules: " + ", ".join(f"{module} {len(reports)} theorems" for module, reports in audited.items()))
        for name in ch.sheets:
            replaced, slots, reports = check_sheet(ch, name)
            print(f"chapter {ch.number} {name}: {slots} sorry slots in the starter, {replaced} filled in the answer, "
                  f"{len(reports)} theorems audited")
        checked = check_contract(ch)
        print(f"chapter {ch.number} contract: " + ("none" if checked is None else f"{checked} checks compiled"))
    unresolved = check_references(present)
    for label, citing in sorted(unresolved.items()):
        print(f"citation of an absent chapter: {label} (cited by chapter {', '.join(map(str, sorted(citing)))})")
    print("cross-references: every citation of a present chapter resolves")
    return 0


# ---------------------------------------------------------------- review pack: embedded fonts, PDF, mobile width

FONT_FILES = {
    "RedesignKR": ("/usr/share/fonts/opentype/noto/NotoSansCJK-Regular.ttc", "KR"),
    "RedesignSym": ("/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf", None),
    "RedesignMono": ("/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf", None),
}


def font_embedder():
    """Return a function that embeds subset Korean, symbol and monospace fonts into a page.

    Needs fontTools and brotli (`python3 -m pip install fonttools brotli`). The subsets make the page
    readable in browsers that have no Korean font, such as a headless Chrome in a minimal image.
    """
    try:
        import base64
        import io
        from fontTools import subset
        from fontTools.ttLib import TTCollection, TTFont
    except ImportError as error:
        raise RedesignError("embedding fonts needs fontTools and brotli: python3 -m pip install fonttools brotli") from error

    def load(path, region):
        if region is None:
            return TTFont(path)
        for font in TTCollection(path).fonts:
            if any(region in str(name) for name in font["name"].names if name.nameID == 1):
                return font
        raise RedesignError(f"no {region} face in {path}")

    loaded = {family: load(path, region) for family, (path, region) in FONT_FILES.items()}
    covered = set().union(*(set(font.getBestCmap()) for font in loaded.values()))

    def embed(html):
        text = {ord(ch) for ch in html if not ch.isspace()} | set(range(0x20, 0x7f))
        missing = sorted(chr(c) for c in text - covered if c > 0x7f)
        if missing:
            raise RedesignError(f"no embedded font has these characters: {''.join(missing)}")
        faces = []
        for family, (path, region) in FONT_FILES.items():
            font = load(path, region)
            options = subset.Options()
            options.verbose = False
            options.flavor = "woff2"
            options.layout_features = ["*"]
            options.notdef_outline = True
            subsetter = subset.Subsetter(options)
            subsetter.populate(unicodes=text)
            subsetter.subset(font)
            buffer = io.BytesIO()
            options.flavor = "woff2"
            font.flavor = "woff2"
            font.save(buffer)
            data = base64.b64encode(buffer.getvalue()).decode()
            faces.append(f'@font-face{{font-family:"{family}";src:url(data:font/woff2;base64,{data}) format("woff2")}}')
        return html.replace("<style>", "<style>" + "".join(faces), 1)

    return embed


def chrome(args, *, timeout=180):
    exe = shutil.which("google-chrome") or shutil.which("chromium") or shutil.which("chrome")
    if not exe:
        raise RedesignError("Chrome is needed to make the PDF and to measure the mobile width")
    with tempfile.TemporaryDirectory() as profile:
        env = {"HOME": profile, "PATH": "/usr/bin:/bin"}
        result = subprocess.run(
            [exe, "--headless", "--no-sandbox", "--disable-gpu", "--disable-dev-shm-usage", "--no-zygote",
             "--disable-crash-reporter", "--allow-file-access-from-files", f"--user-data-dir={profile}", *args],
            env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
    return result


def mobile_overflow(path, width=390):
    """Layout width of the page inside a `width`-pixel frame; the page must not be wider than the frame."""
    with tempfile.TemporaryDirectory() as work:
        probe = Path(work) / "probe.html"
        probe.write_text(
            f'<!doctype html><title>pending</title><iframe id="f" src="{path.resolve().as_uri()}" '
            f'style="width:{width}px;height:900px;border:0"></iframe>'
            '<script>f.onload=()=>{const d=f.contentDocument.documentElement;'
            'document.title="W"+d.scrollWidth+"/"+d.clientWidth}</script>')
        result = chrome(["--virtual-time-budget=4000", "--dump-dom", probe.as_uri()])
    found = re.search(r"<title>W(\d+)/(\d+)</title>", result.stdout)
    if not found:
        raise RedesignError("could not measure the mobile width:\n" + result.stdout[-400:])
    return int(found[1]), int(found[2])


def pdf_pages(html_path, pdf_path):
    result = chrome(["--no-pdf-header-footer", f"--print-to-pdf={pdf_path}", html_path.resolve().as_uri()])
    if not pdf_path.exists():
        raise RedesignError("Chrome produced no PDF:\n" + result.stdout[-400:])
    info = subprocess.run(["pdfinfo", str(pdf_path)], text=True, stdout=subprocess.PIPE, check=True).stdout
    text = subprocess.run(["pdftotext", str(pdf_path), "-"], text=True, stdout=subprocess.PIPE, check=True).stdout
    return int(re.search(r"Pages:\s+(\d+)", info)[1]), text


def relink_pdf(pdf, html_root, pdf_root):
    """Rewrite the absolute file:// links Chrome prints into links relative to the PDF itself.

    Chrome resolves every relative href of the page against the page's absolute path, so a printed PDF
    points at the machine that made it. Each link into the rendered HTML tree becomes a relative link to
    the PDF made from the same page (fragment kept). Needs pypdf (`python3 -m pip install pypdf`).
    Returns (rewritten, external) link counts; fails on a file:// link that leaves the HTML tree.
    """
    try:
        from pypdf import PdfReader, PdfWriter
        from pypdf.generic import NameObject, TextStringObject
    except ImportError as error:
        raise RedesignError("relinking the PDF needs pypdf: python3 -m pip install pypdf") from error
    import os
    from urllib.parse import unquote, urlsplit

    writer = PdfWriter(clone_from=PdfReader(str(pdf)))
    rewritten = external = 0
    for page in writer.pages:
        for annotation in page.get("/Annots") or []:
            action = annotation.get_object().get("/A")
            if not action or action.get("/S") != "/URI":
                continue
            uri = str(action["/URI"])
            parts = urlsplit(uri)
            if parts.scheme != "file":
                external += 1
                continue
            target = Path(unquote(parts.path)).resolve()
            if html_root.resolve() not in target.parents:
                raise RedesignError(f"{pdf.name}: link outside the rendered pages: {uri}")
            relative = target.relative_to(html_root.resolve())
            target_pdf = pdf_root / (relative.with_suffix(".pdf") if relative.suffix == ".html" else relative)
            new = os.path.relpath(target_pdf, pdf.parent) + (f"#{parts.fragment}" if parts.fragment else "")
            action[NameObject("/URI")] = TextStringObject(new)
            rewritten += 1
    with open(pdf, "wb") as handle:
        writer.write(handle)
    leftover = [str(a.get_object()["/A"]["/URI"]) for page in writer.pages for a in (page.get("/Annots") or [])
                if a.get_object().get("/A") and str(a.get_object()["/A"].get("/URI", "")).startswith("file:")]
    if leftover:
        raise RedesignError(f"{pdf.name}: absolute file links remain: {leftover[:3]}")
    return rewritten, external


def pack(out, numbers=None):
    """Reading copies for review: HTML with embedded fonts, PDF per page, and a measurement report."""
    for ch in chapters(numbers):
        verify_inputs(ch)
    render(out / "html", embed=font_embedder(), numbers=numbers)
    lines = []
    for html in sorted((out / "html").rglob("*.html")):
        relative = html.relative_to(out / "html")
        pdf = out / "pdf" / relative.with_suffix(".pdf")
        pdf.parent.mkdir(parents=True, exist_ok=True)
        pages, text = pdf_pages(html, pdf)
        relinked, external = relink_pdf(pdf, out / "html", out / "pdf")
        scroll, client = mobile_overflow(html)
        hangul = sum("가" <= ch <= "힣" for ch in text)
        replacement = text.count("�")
        flag = "ok" if scroll <= client else "WIDER THAN THE FRAME"
        lines.append(f"{relative}: {pages} pages in PDF (A4), {hangul} Hangul characters extracted, "
                     f"{replacement} replacement characters, {relinked} links made relative ({external} external), "
                     f"390px frame scrollWidth {scroll} vs {client} {flag}")
        if scroll > client or replacement:
            raise RedesignError("render check failed: " + lines[-1])
    (out / "report.txt").write_text("\n".join(lines) + "\n")
    return lines


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    v = sub.add_parser("verify")
    v.add_argument("--chapter", type=int, action="append")
    r = sub.add_parser("render")
    r.add_argument("--out", required=True, type=Path)
    r.add_argument("--chapter", type=int, action="append")
    k = sub.add_parser("pack", help="HTML with embedded fonts + PDF + mobile-width report (needs fontTools, Chrome)")
    k.add_argument("--out", required=True, type=Path)
    k.add_argument("--chapter", type=int, action="append")
    args = parser.parse_args()
    try:
        if args.command == "verify":
            raise SystemExit(verify(args.chapter))
        if args.command == "pack":
            print("\n".join(pack(args.out, args.chapter)))
        else:
            print(render(args.out, numbers=args.chapter))
    except (OSError, RedesignError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")
