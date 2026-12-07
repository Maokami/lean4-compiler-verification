"""Render and verify the pilot rewrite of chapter 3 kept under redesign/.

The pilot is separate from the public book: its Lean package, manuscript and exercise sheets live in
redesign/, and nothing here is listed in tools/practice-files.txt or served by tools/release_site.py.

    python3 tools/redesign.py render --out DIR   # build pages (fresh directory)
    python3 tools/redesign.py verify             # lake build, numbers, quotes, sheets
"""
import argparse
import re
import shutil
import subprocess
import sys
import tempfile
from html import escape
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
ROOT = REPO / "redesign"
CH03 = ROOT / "ch03"
MODULES = ("Core", "Examples", "Companion")
CORE_AXIOMS = {"propext", "Quot.sound"}
# The same set pilot/check_exercise.py accepts from learners.
SHEET_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NUMBERED = ["정의 3.1", "정의 3.2", "보조정리 3.3", "정리 3.4", "정의 3.5", "정리 3.6", "정의 3.7", "정리 3.8"]
SHEETS = ("Exercise", "Homework")
QUOTE = re.compile(r"{{(\w+)(?:\|(stmt))?}}")
MARKER = re.compile(r"^-- book:(\w+)\n(.*?)^-- book:end$", re.M | re.S)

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


class RedesignError(Exception):
    pass


def snippets():
    found = {}
    for module in MODULES:
        source = (ROOT / "Redesign03" / f"{module}.lean").read_text()
        if re.search(r"\b(sorry|sorryAx|admit|axiom)\b", re.sub(r"/-.*?-/", "", source, flags=re.S)):
            raise RedesignError(f"unfinished proof or axiom in {module}.lean")
        for key, code in MARKER.findall(source):
            if key in found:
                raise RedesignError(f"duplicate snippet {key}")
            found[key] = code.strip("\n")
    return found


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


def render_body(source, code):
    """Expand quotations, rule macros and inline math in a manuscript fragment."""
    unknown = sorted({m[0] for m in QUOTE.findall(source)} - set(code))
    if unknown:
        raise RedesignError(f"quotations without a Lean snippet: {unknown}")

    def quote(match):
        text = code[match[1]]
        if match[2]:
            cut = text.find(":= by")
            if cut < 0:
                raise RedesignError(f"{match[1]}: statement quotation needs a ':= by' proof to elide")
            text = text[:cut + len(":= by")] + "\n  -- 증명은 Redesign03/Companion.lean"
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


def page(title, body, *, banner=True, extra_nav=""):
    note = ('<p class="banner">개편 시범판 원고다. 공개된 <code>book/chapters/03</code>(구조적 귀납)과는 다른 원고이며 '
            '공개 사이트와 실습 ZIP에 들어가지 않는다.</p>') if banner else ""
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


def sheet_page(kind, name, lean):
    label = {"sheets": "시트", "answers": "풀이"}[kind]
    other = "answers" if kind == "sheets" else "sheets"
    other_label = {"sheets": "시트", "answers": "풀이"}[other]
    nav = (f'<nav><a href="../redesign-chapter03-ko.html">제3장 본문</a> · '
           f'<a href="../{other}/{name}.html">{name} {other_label}</a></nav>')
    return page(f"제3장 {name} {label} (개편 시범판)", sheet_body(lean), extra_nav=nav)


def check_numbering(source):
    positions = []
    for label in NUMBERED:
        found = [m.start() for m in re.finditer(rf"<strong>{re.escape(label)} ", source)]
        if len(found) != 1:
            raise RedesignError(f"{label} must appear exactly once as a bold heading, found {len(found)}")
        positions.append(found[0])
    if positions != sorted(positions):
        raise RedesignError("numbered statements are out of order")
    for number in range(1, 10):
        if len(re.findall(rf"<h2>3\.{number} ", source)) != 1:
            raise RedesignError(f"section 3.{number} heading missing or duplicated")


def check_unused_snippets(source, code):
    unused = sorted(set(code) - {m[0] for m in QUOTE.findall(source)})
    if unused:
        raise RedesignError(f"Lean snippets never quoted by the manuscript: {unused}")


def render(out, *, embed=None):
    source = (CH03 / "ko.html").read_text()
    code = snippets()
    check_numbering(source)
    check_unused_snippets(source, code)
    body = render_body(source, code)
    body = re.sub(r'href="sheets/(\w+)\.lean"', r'href="sheets/\1.html"', body)
    if out.exists():
        raise RedesignError(f"choose a fresh output directory: {out}")
    out.mkdir(parents=True)
    pages = {out / "redesign-chapter03-ko.html": page("제3장 · 최적화와 의미 동치 (개편 시범판)", body)}
    for kind in ("sheets", "answers"):
        (out / kind).mkdir()
        for name in SHEETS:
            lean = (CH03 / kind / f"{name}.lean").read_text()
            pages[out / kind / f"{name}.html"] = sheet_page(kind, name, lean)
    for path, html in pages.items():
        path.write_text(embed(html) if embed else html)
    return out


# ---------------------------------------------------------------- numbers: independent recomputation

class Mat:
    def __init__(self, rows, cols, entry):
        self.rows, self.cols = rows, cols
        self.data = [[entry(i, j) for j in range(cols)] for i in range(rows)]

    def t(self):
        return Mat(self.cols, self.rows, lambda i, j: self.data[j][i])

    def shape(self):
        return (self.rows, self.cols)

    def rows_text(self):
        return ", ".join("[" + ", ".join(str(v).replace("-", "−") for v in row) + "]" for row in self.data)


def compact(m):
    return "[" + ",".join("[" + ",".join(str(v).replace("-", "−") for v in row) + "]" for row in m.data) + "]"


def add(a, b):
    if a.rows != b.rows or a.cols != b.cols:
        return ("error", (a.shape(), b.shape()))
    return ("ok", Mat(a.rows, a.cols, lambda i, j: a.data[i][j] + b.data[i][j]))


def ev(rho, e):
    tag = e[0]
    if tag == "lit":
        return ("ok", e[1])
    if tag == "var":
        return ("ok", rho[e[1]])
    if tag == "T":
        r = ev(rho, e[1])
        return ("ok", r[1].t()) if r[0] == "ok" else r
    left = ev(rho, e[1])
    if left[0] == "error":
        return left
    right = ev(rho, e[2])
    return right if right[0] == "error" else add(left[1], right[1])


def walk(f, e):
    if e[0] in ("lit", "var"):
        return e
    if e[0] == "T":
        return f(walk(f, e[1]))
    return ("+", walk(f, e[1]), walk(f, e[2]))


def cancel(c):
    return c[1] if c[0] == "T" else ("T", c)


def show(e):
    return {"lit": lambda: "⟨B⟩", "var": lambda: e[1], "T": lambda: f"T({show(e[1])})",
            "+": lambda: f"{show(e[1])}+{show(e[2])}"}[e[0]]()


def fmt_shape(p):
    return f"{p[0]}×{p[1]}"


def numbers(source):
    """Recompute every number the prose states and require the literal text in the manuscript."""
    A = Mat(2, 3, lambda i, j: 3 * i + j - 2)
    B = Mat(2, 3, lambda i, j: 1)
    D = Mat(3, 1, lambda i, j: 2 - i)
    rho_a = {"x": A, "y": D}
    rho_d = {"x": D, "y": D}
    x, y, lit_b = ("var", "x"), ("var", "y"), ("lit", B)
    total = ("+", x, lit_b)
    big_e = ("T", ("T", total))
    claims = []

    def need(text, why):
        claims.append((text, why))

    S = ev(rho_a, total)[1]
    need(A.rows_text(), "A")
    need(B.rows_text(), "B")
    need(", ".join(f"[{v}]" for v in [2, 1, 0]), "D")
    need(S.rows_text(), "S = A + B")
    need(S.t().rows_text(), "τ(S)")
    assert ev(rho_a, big_e)[1].rows_text() == S.rows_text(), "E must return S on ρ_A"
    assert ev(rho_a, ("T", total))[1].shape() == (3, 2)
    status, err = ev(rho_d, total)
    assert status == "error" and err == ((3, 1), (2, 3)), err
    for r in (("T", total), big_e):
        assert ev(rho_d, r) == ("error", err)
    need(f"mismatch}}({fmt_shape(err[0])},\\,{fmt_shape(err[1])})", "first error of E on ρ_D")
    swap = ("+", lit_b, x)
    assert ev(rho_a, swap)[1].rows_text() == S.rows_text()
    swapped = ev(rho_d, swap)
    assert swapped == ("error", ((2, 3), (3, 1)))
    need(f"mismatch}}({fmt_shape(swapped[1][0])},\\,{fmt_shape(swapped[1][1])})", "swapped operands")
    # opt table
    expected = {("T", x): "T(x)", ("T", ("T", x)): "x", ("T", ("T", ("T", x))): "T(x)", big_e: "x+⟨B⟩"}
    for expr, text in expected.items():
        assert show(walk(cancel, expr)) == text, (show(expr), show(walk(cancel, expr)))
        # opt must preserve meaning on both environments
        for rho in (rho_a, rho_d):
            before, after = ev(rho, expr), ev(rho, walk(cancel, expr))
            assert before[0] == after[0]
            assert (before[1].rows_text() == after[1].rows_text()) if before[0] == "ok" else before == after
    # section 3.7
    zero03, zero00 = Mat(0, 3, lambda i, j: 0), Mat(0, 0, lambda i, j: 0)
    always = ev(rho_a, ("+", lit_b, ("lit", D)))
    assert always == ("error", ((2, 3), (3, 1)))
    dist_left = ("+", ("T", x), ("T", y))
    dist_right = ("T", ("+", x, y))
    left, right = ev(rho_a, dist_left), ev(rho_a, dist_right)
    assert left == ("error", ((3, 2), (1, 3))) and right == ("error", ((2, 3), (3, 1)))
    need("mismatch}(3×2,\\,1×3)", "§3.7 (3) left")
    need("mismatch}(2×3,\\,3×1)", "§3.7 (3) right")
    ok_rho = {"x": A, "y": B}
    lv, rv = ev(ok_rho, dist_left), ev(ok_rho, dist_right)
    assert lv[0] == rv[0] == "ok" and lv[1].rows_text() == rv[1].rows_text()
    need(compact(lv[1]), "§3.7 (3) sum of the transposes")
    need(compact(A.t()), "τ(A)")
    assert add(zero03, zero03)[0] == "ok" and add(zero03, zero00) == ("error", ((0, 3), (0, 0)))
    need("mismatch}(0×3,\\,0×0)", "§3.7 (4)")
    # Section 3.7 (3) for every pair of shapes with each axis in 0..3: 256 pairs
    def swap(p):
        return (p[1], p[0])
    outcomes = {"success": 0, "same error": 0, "different error": 0}
    shapes = [(r, c) for r in range(4) for c in range(4)]
    for p in shapes:
        for q in shapes:
            X, Y = Mat(*p, lambda i, j: i + 2 * j + 1), Mat(*q, lambda i, j: 3 * i - j)
            rho = {"x": X, "y": Y}
            lft, rgt = ev(rho, dist_left), ev(rho, dist_right)
            if lft[0] == rgt[0] == "ok":
                assert p == q and lft[1].shape() == rgt[1].shape() and lft[1].data == rgt[1].data
                outcomes["success"] += 1
            else:
                assert lft[0] == rgt[0] == "error" and p != q
                assert lft[1] == (swap(p), swap(q)) and rgt[1] == (p, q)
                outcomes["same error" if lft == rgt else "different error"] += 1
                assert (lft == rgt) == (p[0] == p[1] and q[0] == q[1])
    assert outcomes == {"success": 16, "same error": 12, "different error": 228}, outcomes
    need("mismatch}(2×2,\\,3×3)", "§3.7 (3) squares")
    # badDrop trial
    sym = Mat(2, 2, lambda i, j: i + j)
    asym = Mat(2, 2, lambda i, j: 2 * i + j)
    assert sym.t().data == sym.data and asym.t().data != asym.data
    need(compact(sym), "symmetric matrix")
    need(compact(asym), "asymmetric matrix")
    need(compact(asym.t()), "τ(asymmetric)")
    missing = [f"{why}: {text!r}" for text, why in claims if text not in source]
    if missing:
        raise RedesignError("manuscript does not state recomputed values:\n  " + "\n  ".join(missing))
    return len(claims)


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


def axioms_of(source, names, allowed=SHEET_AXIOMS, imports=""):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "Axioms.lean"
        path.write_text(imports + source + "\n" + "\n".join(f"#print axioms Redesign03.{n}" for n in names) + "\n")
        result = lean(["env", "lean", str(path)])
    reports = {}
    for name in names:
        matches = [line for line in result.stdout.splitlines() if f"'Redesign03.{name}'" in line]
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


def check_sheet(name, *, starter=None, answer=None):
    starter_text = starter if starter is not None else (CH03 / "sheets" / f"{name}.lean").read_text()
    answer_text = answer if answer is not None else (CH03 / "answers" / f"{name}.lean").read_text()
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
    reports = axioms_of(answer_text, theorem_names(answer_text))
    return len(replaced), slots, reports


def audit_modules():
    """Every theorem of the chapter modules, with the axioms it depends on."""
    audited = {}
    for module, allowed in (("Core", CORE_AXIOMS), ("Companion", CORE_AXIOMS), ("Examples", SHEET_AXIOMS)):
        names = theorem_names((ROOT / "Redesign03" / f"{module}.lean").read_text())
        names = [n for n in names if not n.startswith("_")]
        header = f"import Redesign03.{module}\n"
        audited[module] = axioms_of("", names, allowed, header)
    return audited


def verify_inputs():
    """Lean build, quotations, numbering and recomputed numbers; returns (snippets, number of values)."""
    lean(["build"])
    source = (CH03 / "ko.html").read_text()
    code = snippets()
    check_numbering(source)
    check_unused_snippets(source, code)
    return code, numbers(source)


def verify():
    code, stated = verify_inputs()
    with tempfile.TemporaryDirectory() as work:
        out = render(Path(work) / "pages")
        text = (out / "redesign-chapter03-ko.html").read_text()
        for leftover in ("{{", "[[rule", "$"):
            if leftover in text:
                raise RedesignError(f"rendered page still contains {leftover!r}")
    print(f"manuscript: {len(code)} Lean snippets quoted, {stated} recomputed values found, numbering ok")
    audited = audit_modules()
    print("modules: " + ", ".join(f"{module} {len(reports)} theorems" for module, reports in audited.items()))
    for name in SHEETS:
        replaced, slots, reports = check_sheet(name)
        print(f"{name}: {slots} sorry slots in the starter, {replaced} filled in the answer, "
              f"{len(reports)} theorems audited")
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


def pack(out):
    """Reading copies for review: HTML with embedded fonts, PDF per page, and a measurement report."""
    verify_inputs()
    render(out / "html", embed=font_embedder())
    lines = []
    for html in sorted((out / "html").rglob("*.html")):
        relative = html.relative_to(out / "html")
        pdf = out / "pdf" / relative.with_suffix(".pdf")
        pdf.parent.mkdir(parents=True, exist_ok=True)
        pages, text = pdf_pages(html, pdf)
        scroll, client = mobile_overflow(html)
        hangul = sum("가" <= ch <= "힣" for ch in text)
        replacement = text.count("\ufffd")
        flag = "ok" if scroll <= client else "WIDER THAN THE FRAME"
        lines.append(f"{relative}: {pages} pages in PDF (A4), {hangul} Hangul characters extracted, "
                     f"{replacement} replacement characters, 390px frame scrollWidth {scroll} vs {client} {flag}")
        if scroll > client or replacement:
            raise RedesignError("render check failed: " + lines[-1])
    (out / "report.txt").write_text("\n".join(lines) + "\n")
    return lines


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("verify")
    r = sub.add_parser("render")
    r.add_argument("--out", required=True, type=Path)
    k = sub.add_parser("pack", help="HTML with embedded fonts + PDF + mobile-width report (needs fontTools, Chrome)")
    k.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    try:
        if args.command == "verify":
            raise SystemExit(verify())
        if args.command == "pack":
            print("\n".join(pack(args.out)))
        else:
            print(render(args.out))
    except (OSError, RedesignError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")
