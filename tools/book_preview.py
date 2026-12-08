"""Check a Verso chapter's Lean blocks against pilot/ without building the book.

    python3 tools/book_preview.py verso/ToyJaxBook/Translations/Ch03.lean [CHAPTER]

The chapter's ```lean blocks are joined, in order, into one Lean file that imports the learner
modules of the earlier chapters (pilot/ChapterMM for MM < NN) and is run with `lake env lean` in
pilot/. The script then reports what the Verso build would reject:

* an error in a block without +error, or a +error block without an error;
* a warning in any block (the book is built without warnings);
* a ```leanOutput NAME block whose text is not a message of the block named NAME;
* a Lean line longer than 90 columns.

It reads pilot/ only (no `lake build`), so several chapters can be checked at the same time.
The Verso build (`cd verso && lake build ToyJaxBook.ChNN`) remains the final check.
"""
import json
import re
import subprocess
import sys
import tempfile
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PILOT = ROOT / "pilot"
FENCE = re.compile(r"^```(?P<kind>leanOutput|lean)(?![\w])(?P<options>[^\n]*)\n(?P<code>.*?)^```$", re.M | re.S)


def blocks(source):
    for m in FENCE.finditer(source):
        yield m["kind"], m["options"].strip(), m["code"], source.count("\n", 0, m.start()) + 1


def option_name(options):
    found = re.search(r"\(name := ([^)\s]+)\)", options)
    return found[1] if found else None


def flag(options, name):
    found = re.search(r"(?:^|\s)([+-])" + name + r"(?:\s|$)", options)
    return None if found is None else found[1] == "+"


def main():
    path = Path(sys.argv[1]).resolve()
    number = int(sys.argv[2]) if len(sys.argv) > 2 else int(re.search(r"Ch(\d\d)\.lean$", path.name)[1])
    source = path.read_text()
    lean, outputs = [], defaultdict(list)
    for kind, options, code, line in blocks(source):
        if kind == "lean":
            lean.append((options, code, line))
        else:
            outputs[options.split()[0]].append((code.strip("\n"), line))
    header = "".join(f"import Chapter{m:02}\n" for m in range(1, number))
    text, spans = header, []
    for options, code, line in lean:
        start = text.count("\n") + 1
        text += code if code.endswith("\n") else code + "\n"
        spans.append((start, text.count("\n"), options, line))
        text += "\n"
    problems = []
    for options, code, line in lean:
        for i, l in enumerate(code.split("\n")):
            if len(l) > 90:
                problems.append(f"line {line + 1 + i}: Lean line longer than 90 columns")
    with tempfile.TemporaryDirectory() as work:
        file = Path(work) / f"Preview{number:02}.lean"
        file.write_text(text)
        run = subprocess.run(["lake", "env", "lean", "--json", str(file)], cwd=PILOT,
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    messages = defaultdict(list)
    for raw in run.stdout.splitlines():
        try:
            m = json.loads(raw)
        except json.JSONDecodeError:
            problems.append(raw)
            continue
        row = m["pos"]["line"]
        index = next((i for i, (a, b, _, _) in enumerate(spans) if a <= row <= b), None)
        if index is None:
            problems.append(f"message outside blocks: {m['data']}")
            continue
        messages[index].append((m["severity"], m["data"].strip("\n"), row - spans[index][0]))
    for i, (_, _, options, line) in enumerate(spans):
        found = messages[i]
        errors = [d for s, d, _ in found if s == "error"]
        if flag(options, "error") and not errors:
            problems.append(f"line {line}: +error block elaborates without an error")
        if not flag(options, "error"):
            for d in errors:
                problems.append(f"line {line}: error in block: {d}")
        for s, d, _ in found:
            if s == "warning":
                problems.append(f"line {line}: warning in block: {d}")
        name = option_name(options)
        if name:
            texts = [d for _, d, _ in found]
            for expected, at in outputs.pop(name, []):
                if expected not in texts:
                    problems.append(f"line {at}: leanOutput {name} matches no message of its block; messages:\n"
                                    + "\n---\n".join(texts))
    for name, rest in outputs.items():
        for _, at in rest:
            problems.append(f"line {at}: leanOutput {name} has no lean block with (name := {name})")
    if problems:
        print("\n".join(problems))
        raise SystemExit(1)
    print(f"{path}: {len(lean)} Lean blocks agree with pilot chapters before {number}")


if __name__ == "__main__":
    main()
