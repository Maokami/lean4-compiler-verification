"""Build and audit the pilot chapters, then promote both languages to a fresh directory."""
import argparse
from html import escape
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from check_exercise import exercise_ids

ROOT = Path(__file__).resolve().parent
DECL = re.compile(r"^(?:inductive|structure|abbrev|def|theorem) (\w+)\b", re.M)
QUOTE = re.compile(r"{{(\w+)}}")
CHAPTERS = {number: (ROOT / "book" / number, exercise_ids(number))
            for number in ("01", "02", "03", "04", "05", "06")}


def checked_source(path):
    source = path.read_text()
    if re.search(r"\b(sorry|sorryAx|admit|axiom)\b", source):
        raise ValueError(f"unfinished proof or axiom in {path.name}")
    return source


def check_release_files(chapters, *, cumulative):
    if cumulative:
        for path in sorted(ROOT.glob("*.lean")):
            if path.name.startswith("My"):
                continue
            checked_source(path)
            subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", path.name],
                           cwd=ROOT, check=True)
    for chapter in chapters:
        start = f"Chapter{chapter}/Start.lean"
        actual = subprocess.check_output(["lake", "env", "lean", start], cwd=ROOT)
        expected = (ROOT / "tests" / f"chapter{chapter}-start.txt").read_bytes()
        if actual != expected:
            raise ValueError(f"unexpected counterexample output from {start}:\n{actual.decode()}")
        for exercise in chapters[chapter][1]:
            answer = ROOT / f"answers/{chapter}/{exercise}.lean"
            checked_source(answer)
            subprocess.run([sys.executable, "check_exercise.py", exercise, answer], cwd=ROOT, check=True)


def sources(chapter):
    snippets = {}
    theorems = []
    for path in sorted((ROOT / f"Chapter{chapter}").glob("*.lean")):
        source = checked_source(path)
        for key, snippet in re.findall(r"^-- book:(\w+)\n(.*?)^-- book:end$", source, re.M | re.S):
            if key in snippets:
                raise ValueError(f"duplicate snippet {chapter}.{key}")
            snippets[key] = snippet.rstrip()
        for match in DECL.finditer(source):
            name = match[1]
            if name in snippets:
                raise ValueError(f"ambiguous declaration {chapter}.{name}")
            snippets[name] = source[match.start():].split("\n\n", 1)[0].strip()
            if match[0].startswith("theorem "):
                theorems.append(name)
    return snippets, theorems


def audit(chapter, theorems):
    module = f"Chapter{chapter}"
    commands = [f"import {module}"]
    commands.extend(f"#print axioms Chapter{chapter}.{name}" for name in theorems)
    output = subprocess.check_output(
        ["lake", "env", "lean", "--stdin"], input="\n".join(commands) + "\n",
        text=True, cwd=ROOT,
    )
    print(output, end="")
    for name in theorems:
        prefix = f"'Chapter{chapter}.{name}' "
        accepted = [prefix + "does not depend on any axioms",
                    prefix + "depends on axioms: [propext]"]
        if not any(line in accepted for line in output.splitlines()):
            raise ValueError(f"unapproved or missing axiom report for {name}")


def render_chapter(stage, chapter, manuscripts, ids):
    snippets, theorems = sources(chapter)
    audit(chapter, theorems)
    if chapter in ("03", "04"):
        shared, _ = sources("02")
        for name in ("Expr", "Env", "eval"):
            if name in snippets:
                raise ValueError(f"ambiguous shared declaration {chapter}.{name}")
            snippets[name] = shared[name]
    for exercise in ids:
        answer = ROOT / f"answers/{chapter}/{exercise}.lean"
        snippets[exercise.replace("-", "_")] = answer.read_text().rstrip()
    references = []
    for lang in ["ko", "en"]:
        body = (manuscripts / f"{lang}.html").read_text()
        found_ids = re.findall(r' id="([^"]+)"', body)
        if found_ids != ids:
            raise ValueError(f"incorrect exercise IDs in {lang}")
        hints = (ROOT / f"hints/{chapter}/{lang}.html").read_text()
        if re.findall(r' id="hint-([^"]+)"', hints) != ids or body.count("<!-- hints -->") != 1:
            raise ValueError(f"incorrect hints in {lang}")
        body = body.replace("<!-- hints -->", hints)
        anchors = set(re.findall(r' id="([^"]+)"', body))
        links = set(re.findall(r' href="#([^"]+)"', body))
        if links - anchors:
            raise ValueError(f"broken internal link in chapter {chapter} ({lang}): {links - anchors}")
        references.append(QUOTE.findall(body))
        body = QUOTE.sub(lambda m: "<pre><code>" + escape(snippets[m[1]])
                         + "</code></pre>", body)
        title = re.search(r"<h1>([^<]+)</h1>", body)[1]
        page = f"""<!doctype html>
<html lang="{lang}"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title}</title>
<style>
body {{ max-width: 47rem; margin: 2rem auto; padding: 0 1rem; line-height: 1.7;
font-family: system-ui,sans-serif; color: #17293c }}
pre {{ padding: 1rem; background: #eff3f5; overflow: auto; line-height: 1.5 }}
details {{ border-left: .2rem solid #598280; padding-left: 1rem }}
summary {{ cursor: pointer }} h2 {{ margin-top: 2.2rem }}
</style><main>{body}</main></html>
"""
        (stage / f"chapter{chapter}-{lang}.html").write_text(page)
    if references[0] != references[1] or set(theorems) - set(references[0]):
        raise ValueError("incomplete or inconsistent chapter references")


def build(out, chapter=None):
    chapters = CHAPTERS if chapter is None else {chapter: CHAPTERS[chapter]}
    targets = [] if chapter is None else [f"Chapter{chapter}"]
    subprocess.run(["lake", "build", *targets], cwd=ROOT, check=True)
    check_release_files(chapters, cumulative=chapter is None)
    with tempfile.TemporaryDirectory(dir=out.parent) as work:
        stage = Path(work) / "site"
        stage.mkdir()
        for number, (manuscripts, ids) in chapters.items():
            render_chapter(stage, number, manuscripts, ids)
        if out.exists() or out.is_symlink():
            raise ValueError(f"choose a fresh output directory: {out}")
        stage.rename(out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--chapter", choices=CHAPTERS, help="build just one chapter")
    try:
        args = parser.parse_args()
        build(args.out, args.chapter)
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")
