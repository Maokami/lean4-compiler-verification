"""Recompute the numbers that the Korean chapters state, independently of the Lean code.

Each chapter has a module tests/numbers/chNN.py with one function `numbers(text) -> int`. It models
matrices, the source language and the compiler in plain Python, recomputes every value that the prose
states and requires the literal text in the manuscript. The Verso build already checks the Lean
blocks and their outputs, so nothing here runs Lean.

The manuscript verso/ToyJaxBook/Translations/ChNN.lean is first turned back into plain text:
inline and display math lose their `$`...`` delimiters (the dollar signs stay, so that `$A[0,0]=3·0+0−2$`
reads as it did in the redesign HTML), code spans lose their backticks, the escapes `\[ \] \* \_` are
undone, link text replaces links, each row of a `:::table` becomes one line of cells joined by " | ",
Lean and shell code blocks disappear, and each run of consecutive `leanOutput` blocks becomes one
`<pre class="out"><code>` block of the lines it prints. English numbers are compared with the
Korean ones by verso/translation.py.

Usage: python3 tests/chapter_numbers.py [--chapter N ...] [--source FILE]
       --source FILE checks one chapter (given by --chapter) against FILE instead of its manuscript.
"""
import argparse
import importlib.util
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
NUMBERS = Path(__file__).resolve().parent / "numbers"
KOREAN = ROOT / "verso/ToyJaxBook/Translations/Ch{:02}.lean"
sys.path.insert(0, str(NUMBERS))
sys.path.insert(0, str(ROOT / "verso"))
from book_lean import CHAPTERS  # noqa: E402
from calc import NumbersError  # noqa: E402

TODO = re.compile(r"^⟦TODO[^\n]*⟧\n?", re.M)
OUTPUT_RUN = re.compile(r"(?:^```leanOutput[^\n]*\n.*?^```$\s*)+", re.M | re.S)
OUTPUT = re.compile(r"^```leanOutput[^\n]*\n(.*?)^```$", re.M | re.S)
FENCE = re.compile(r"^```[^\n]*\n.*?^```$\n?", re.M | re.S)
TABLE = re.compile(r"^:::table[^\n]*\n(.*?)^:::$", re.M | re.S)
DIRECTIVE = re.compile(r"^:::.*\n?", re.M)
TOKEN = re.compile(r"\$\$`(.+?)`|\$`(.+?)`|`([^`\n]+)`", re.S)
LINK = re.compile(r"(?<!\\)\[([^\]\n]+)\]\([^)\n]*\)")
EMPHASIS = re.compile(r"(?<!\\)[*_]")
ESCAPE = re.compile(r"\\([\[\]*_`$])")


def table_text(match):
    rows = [[cell.strip() for cell in re.findall(r"^  \* (.*)$", row, re.M)]
            for row in re.split(r"^\*\n", match[1], flags=re.M) if row.strip()]
    return "\n".join(" | ".join(cells) for cells in rows) + "\n"


def prose(piece):
    piece = LINK.sub(r"\1", piece)
    return ESCAPE.sub(r"\1", EMPHASIS.sub("", piece))


def normalize(source):
    """Plain text of a Korean Verso manuscript, comparable with the prose of the redesign HTML."""
    text = TODO.sub("", source)
    text = OUTPUT_RUN.sub(lambda run: '<pre class="out"><code>' + "\n".join(
        block.rstrip("\n") for block in OUTPUT.findall(run[0])) + "</code></pre>\n", text)
    text = FENCE.sub("", text)
    text = TABLE.sub(table_text, text)
    text = DIRECTIVE.sub("", text)
    parts, end = [], 0
    for token in TOKEN.finditer(text):
        parts.append(prose(text[end:token.start()]))
        display, inline, code = token.groups()
        parts.append(f"${display}$" if display is not None else f"${inline}$" if inline is not None else code)
        end = token.end()
    parts.append(prose(text[end:]))
    return "".join(parts)


def load(number):
    spec = importlib.util.spec_from_file_location(f"chapter_numbers_ch{number:02}", NUMBERS / f"ch{number:02}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check(number, path=None):
    """Return the count of recomputed claims; raise NumbersError when the text lacks one."""
    path = path or Path(str(KOREAN).format(number))
    return load(number).numbers(normalize(path.read_text()))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--chapter", type=int, action="append", choices=CHAPTERS)
    parser.add_argument("--source", type=Path, help="check this file instead of the chapter's manuscript")
    args = parser.parse_args()
    chapters = args.chapter or list(CHAPTERS)
    if args.source and len(chapters) != 1:
        parser.error("--source needs exactly one --chapter")
    failed = False
    for number in chapters:
        try:
            count = check(number, args.source)
        except NumbersError as error:
            failed = True
            print(f"Chapter {number}: {error}", file=sys.stderr)
        except AssertionError as error:
            failed = True
            print(f"Chapter {number}: the recomputation disagrees with its own model: {error!r}", file=sys.stderr)
        else:
            print(f"Chapter {number}: {count} recomputed values found in the manuscript")
    raise SystemExit(1 if failed else 0)


if __name__ == "__main__":
    main()
