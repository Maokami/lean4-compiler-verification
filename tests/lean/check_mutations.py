"""Break the book and the learner project in a copy and require each check to notice.

Usage: python3 tests/lean/check_mutations.py

The copy (tests/lean/workspace.py) links verso/.lake/packages to the checkout
and copies the warm builds, so only the mutated chapter is rebuilt. Build the
book once first, for example with tools/verify.sh. Each mutation is undone
before the next one. A run takes a few minutes, most of it in the two Lean
rebuilds at the end.

The mutation targets are found in the manuscripts at run time, so the check does not
depend on particular sentences or proofs (it needs a C01-CALC solution that writes a
list of rows, a chapter 5 with a leanOutput block and a one-tactic theorem outside a
hidden block).
"""
from contextlib import contextmanager
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from workspace import copy_workspace

PYTHON = sys.executable
CHECK_PILOT = str(Path(__file__).resolve().with_name("check_pilot.py"))


@contextmanager
def mutated(path, old, new):
    original = path.read_text()
    if original.count(old) < 1:
        raise RuntimeError(f"{path}: mutation target not found: {old!r}")
    path.write_text(original.replace(old, new, 1))
    try:
        yield
    finally:
        path.write_text(original)


def expect(command, cwd, *messages, success=False):
    run = subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if (run.returncode == 0) != success or not all(message in run.stdout for message in messages):
        raise RuntimeError(f"unexpected result of {' '.join(map(str, command))}\n{run.stdout[-6000:]}")
    return run.stdout


def leftovers(out):
    return sorted(p.name for p in out.parent.iterdir() if p.name.startswith(f".{out.name}-"))


def first_sentence(text):
    """The first prose sentence after the chapter's metadata (the same rule as tests/english_only_site.py)."""
    body = text.index("%%%\n", text.index("%%%\n", text.index("#doc (Manual)")) + 4) + 4
    return re.compile(r"^[A-Z][^\n]*[.?]$", re.M).search(text, body)[0]


def solution_block(text, exercise):
    """The first ```lean -keep block after the tag of an exercise's solution."""
    start = text.index(f'tag := "sol-{exercise}"')
    return re.compile(r"^```lean -keep\n.*?^```$", re.M | re.S).search(text, start)[0]


def main():
    with TemporaryDirectory() as directory:
        root = Path(directory)
        pilot = copy_workspace(root, verso=True)
        verso = root / "verso"
        book = verso / "ToyJaxBook"

        # (a) A book solution that fails the learner checker: a wrong value is reported with
        # the check's own message, and a sorry in the solution block is rejected.
        first = book / "Ch01.lean"
        block = solution_block(first.read_text(), "C01-CALC")
        message = re.search(r'fail "([^"]+)"', (pilot / "checks/01/C01-CALC.lean").read_text())[1]
        if "[[" not in block:
            raise RuntimeError(f"no list of rows to change in the C01-CALC solution:\n{block}")
        with mutated(first, block, block.replace("[[", "[[7, ", 1)):
            expect([PYTHON, "verso/check_learner.py", "--chapter", "1"], root,
                   "C01-CALC: the book solution fails the learner checker", message)
        exercise = sorted(p.stem for p in (pilot / "exercises/01").glob("*.lean"))[0]
        block = solution_block(first.read_text(), exercise)
        with mutated(first, block, block[:-3] + "\ntheorem brokenByTest : False := by\n  sorry\n```"):
            expect([PYTHON, "verso/check_learner.py", "--chapter", "1"], root,
                   f"{exercise}: the book solution fails the learner checker", "uses `sorry`")
        print("Blocked: a wrong value and a sorry in book solutions fail verso/check_learner.py.")

        # The learner project and the book must keep the same declarations.
        with mutated(pilot / "Chapter02/Core.lean", "\n", "\n\ndef brokenByTest : Nat := 0\n"):
            expect([PYTHON, "verso/check_learner.py", "--chapter", "2", "--skip-solutions"], root,
                   "learner declaration missing from the book", "brokenByTest")
        print("Blocked: a learner declaration that differs from the book.")

        # The downloaded project prints the outputs that the chapters promise, without axioms.
        with mutated(pilot / "Chapter01/Core.lean", "\n", "\n#eval 424242\n"):
            expect([PYTHON, CHECK_PILOT, str(pilot)], root,
                   "unexpected output from Chapter01/Core.lean")
        with mutated(pilot / "Chapter05.lean", "\n", "\naxiom undetected : False\n"):
            expect([PYTHON, CHECK_PILOT, str(pilot)], root,
                   "unfinished proof or axiom in Chapter05.lean")
        print("Blocked: changed Core output and an axiom in the learner project.")

        # (c) An English paragraph edited without re-stamping the Korean chapter.
        english = book / "Ch03.lean"
        paragraph = first_sentence(english.read_text())
        with mutated(english, paragraph, paragraph + " An edit without a new stamp."):
            queue = expect([PYTHON, "verso/translation.py", "--queue"], root, success=True)
            if "03" not in queue.split():
                raise RuntimeError(f"translation queue misses the stale chapter 3: {queue}")
            expect([PYTHON, "verso/translation.py", "--check", "3"], root, "Chapter 3: out of date")
            # Other chapters may already wait (after a terminology change, for example).
            summary = expect([PYTHON, "verso/translation.py"], root, "Outstanding chapters:", success=True)
            if "3" not in summary.split("Outstanding chapters:", 1)[1].split():
                raise RuntimeError(f"the translation summary misses the stale chapter 3: {summary}")
        print("Reported: an unstamped English edit makes the Korean chapter stale.")

        # (d) The Korean mirror changes a code fence. Only current chapters are compared,
        # so a chapter that waits (after a terminology change, for example) is stamped current first.
        korean = book / "Translations/Ch02.lean"
        header = "".join(korean.read_text().splitlines(keepends=True)[:2])
        stamp = subprocess.check_output([PYTHON, "-c", "import translation; print(translation.header("
                                         "translation.chapter_paths(2)[0].read_text()), end='')"],
                                        cwd=verso, text=True)
        with mutated(korean, header, stamp), mutated(korean, "```lean\n", "```lean\n-- changed in translation\n"):
            changed = ("Chapter 2:", "changed formula, code, or link destination")
            expect([PYTHON, "verso/translation.py"], root, *changed)
            expect([PYTHON, "verso/translation.py", "--check", "2"], root, *changed)
        print("Blocked: a Korean code block that differs from the English one.")

        # (b) Elaboration failures stop the site build without leaving output.
        out = root / "site"
        out.mkdir()
        expect([PYTHON, "verso/build_site.py", "--out", str(out)], root, "choose a fresh directory")
        out.rmdir()
        chapter = book / "Ch05.lean"
        text = chapter.read_text()
        output = re.compile(r"^```leanOutput [^\n]*\n", re.M).search(text)[0]
        # A tactic proof whose body is replaced by `skip`, which leaves the goal unsolved.
        proof = re.compile(r"^(theorem\b[^`]*?:= by\n)(?:  [^\n]*\n)+", re.M).search(text)
        for old, new, reason, message in [
            (output, output + "mutated first line\n", "a changed leanOutput", "Didn't match"),
            (proof[0], proof[1] + "  skip\n", "an unfinished proof", "unsolved goals"),
        ]:
            with mutated(chapter, old, new):
                expect([PYTHON, "verso/build_site.py", "--out", str(out)], root, "ToyJaxBook/Ch05.lean", message)
            if out.exists() or leftovers(out):
                raise RuntimeError(f"failed build left output: {leftovers(out)}")
            print(f"Blocked: {reason} in Ch05.lean stops build_site.py, which leaves no directory.")


if __name__ == "__main__":
    main()
