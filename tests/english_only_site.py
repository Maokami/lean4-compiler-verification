"""Build the public site that an English-only merge produces.

Copies the workspace, changes one prose sentence of an English chapter (default 3)
without re-stamping its Korean translation, and builds the public edition into OUT.
That Korean chapter then waits for its translation, exactly as after merging an
English correction before the translation proposal. With --terminology it instead
adds one terminology policy line (the plural "matrices" of the glossary entry
"matrix"), which every chapter uses, so every Korean chapter waits, including the
last current one. The general site tests and the browser tests run on these sites
too (tools/verify.sh, book.yml).

Usage: python3 tests/english_only_site.py OUT [--chapter N | --terminology]
"""
import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "lean"))
from workspace import copy_workspace  # noqa: E402

DEFAULT_CHAPTER = 3
EDIT = " This sentence stands for an English-only correction."


def edit_english(root, chapter):
    path = root / f"verso/ToyJaxBook/Ch{chapter:02}.lean"
    text = path.read_text()
    # The first prose paragraph after the chapter's metadata (goals come first).
    body = text.index("%%%\n", text.index("%%%\n", text.index("#doc (Manual)")) + 4) + 4
    match = re.compile(r"^[A-Z][^\n]*[.?]$", re.M).search(text, body)
    if not match:
        raise ValueError(f"no prose sentence to edit in chapter {chapter}")
    path.write_text(text[:match.end()] + EDIT + text[match.end():])


def edit_terminology(root):
    path = root / "verso/term-evidence.json"
    policy = json.loads(path.read_text())
    if "matrix" in policy:
        raise ValueError("the terminology policy already has an entry for matrix")
    policy = {"matrix": {"source_aliases": ["matrices"]}, **policy}
    path.write_text(json.dumps(policy, ensure_ascii=False, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("out", type=Path)
    which = parser.add_mutually_exclusive_group()
    which.add_argument("--chapter", type=int, default=DEFAULT_CHAPTER, choices=range(1, 7))
    which.add_argument("--terminology", action="store_true",
                       help="change one terminology policy line so that every chapter waits")
    args = parser.parse_args()
    out = args.out.absolute()
    chapters = range(1, 7) if args.terminology else [args.chapter]
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        copy_workspace(root, verso=True)
        if args.terminology:
            edit_terminology(root)
        else:
            edit_english(root, args.chapter)
        states = json.loads(subprocess.check_output(
            [sys.executable, "-c", "import json, translation; print(json.dumps(translation.states()))"],
            cwd=root / "verso", text=True))
        not_stale = [n for n in chapters if states[str(n)] != "stale"]
        if not_stale:
            raise SystemExit(f"chapters {not_stale} are not stale: {states}")
        subprocess.run([sys.executable, "verso/build_site.py", "--public", "--out", str(out)], cwd=root, check=True)
    what = "terminology, every chapter" if args.terminology else f"chapter {args.chapter}"
    print(f"English-only site ({what}) written to {out}")


if __name__ == "__main__":
    main()
