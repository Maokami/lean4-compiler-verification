"""Build the public site that an English-only merge produces.

Copies the workspace, changes one prose sentence of the English chapter 3 without
re-stamping its Korean translation, and builds the public edition into OUT. The
Korean chapter 3 then waits for its translation, exactly as after merging an
English correction before the translation proposal. The general site tests and
the browser tests run on this site too (tools/verify.sh, book.yml).

Usage: python3 tests/english_only_site.py OUT
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "lean"))
from workspace import copy_workspace  # noqa: E402

CHAPTER = 3
EDIT = " This sentence stands for an English-only correction."


def edit_english(root):
    path = root / f"verso/ToyJaxBook/Ch{CHAPTER:02}.lean"
    text = path.read_text()
    # The first prose paragraph after the chapter's metadata (goals come first).
    body = text.index("%%%\n", text.index("%%%\n", text.index("#doc (Manual)")) + 4) + 4
    match = re.compile(r"^[A-Z][^\n]*[.?]$", re.M).search(text, body)
    if not match:
        raise ValueError("no prose sentence to edit in chapter 3")
    path.write_text(text[:match.end()] + EDIT + text[match.end():])


def main():
    out = Path(sys.argv[1]).absolute()
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        copy_workspace(root, verso=True)
        edit_english(root)
        state = subprocess.check_output(
            [sys.executable, "-c", f"import translation; print(translation.state({CHAPTER}))"],
            cwd=root / "verso", text=True).strip()
        if state != "stale":
            raise SystemExit(f"chapter {CHAPTER} translation is {state!r}, expected 'stale'")
        subprocess.run([sys.executable, "verso/build_site.py", "--public", "--out", str(out)], cwd=root, check=True)
    print(f"English-only site written to {out}")


if __name__ == "__main__":
    main()
