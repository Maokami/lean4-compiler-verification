"""Break the book and the learner project in a copy and require each check to notice.

Usage: python3 tests/lean/check_mutations.py

The copy (tests/lean/workspace.py) links verso/.lake/packages to the checkout
and copies the warm builds, so only the mutated chapter is rebuilt. Build the
book once first, for example with tools/verify.sh. Each mutation is undone
before the next one. A run takes a few minutes, most of it in the two Lean
rebuilds at the end.
"""
from contextlib import contextmanager
from pathlib import Path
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


def main():
    with TemporaryDirectory() as directory:
        root = Path(directory)
        pilot = copy_workspace(root, verso=True)
        verso = root / "verso"
        book = verso / "ToyJaxBook"

        # (a) A book solution that fails the learner checker.
        with mutated(book / "Ch01.lean", "((1, 3), [[2, 1, 0]])", "((1, 3), [[0, 1, 2]])"):
            expect([PYTHON, "verso/check_learner.py", "--chapter", "1"], root,
                   "C01-CALC: the book solution fails the learner checker",
                   "The prediction in closedResult is incorrect.")
        print("Blocked: a broken book solution fails verso/check_learner.py.")

        # The learner project and the book must keep the same declarations.
        with mutated(pilot / "Chapter02/Core.lean", "    else .error (.shapeMismatch (shape left) (shape right))",
                     "    else .ok left"):
            expect([PYTHON, "verso/check_learner.py", "--chapter", "2", "--skip-solutions"], root,
                   "learner declaration missing from the book", "book declaration missing from pilot/Chapter02")
        print("Blocked: a learner declaration that differs from the book.")

        # The downloaded project prints the outputs that the chapters promise, without axioms.
        with mutated(pilot / "Chapter01/Start.lean", "#eval view sample", "#eval view column"):
            expect([PYTHON, CHECK_PILOT, str(pilot)], root,
                   "unexpected counterexample output from Chapter01/Start.lean")
        with mutated(pilot / "Chapter06.lean", "\n", "\naxiom undetected : False\n"):
            expect([PYTHON, CHECK_PILOT, str(pilot)], root,
                   "unfinished proof or axiom in Chapter06.lean")
        print("Blocked: changed Start output and an axiom in the learner project.")

        # (c) An English paragraph edited without re-stamping the Korean chapter.
        english = book / "Ch03.lean"
        paragraph = "This chapter adds the first transformation and the proof technique for it."
        with mutated(english, paragraph, paragraph.replace("first", "next")):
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
        # so a chapter that waits (after a terminology change) is stamped current first.
        korean = book / "Translations/Ch02.lean"
        header = "".join(korean.read_text().splitlines(keepends=True)[:2])
        stamp = subprocess.check_output([PYTHON, "-c", "import translation; print(translation.header("
                                         "translation.chapter_paths(2)[0].read_text()), end='')"],
                                        cwd=verso, text=True)
        with mutated(korean, header, stamp), \
                mutated(korean, "abbrev Env := String → Matrix", "abbrev Env := String → Int"):
            changed = ("Chapter 2:", "changed formula, code, or link destination")
            expect([PYTHON, "verso/translation.py"], root, *changed)
            expect([PYTHON, "verso/translation.py", "--check", "2"], root, *changed)
        print("Blocked: a Korean code block that differs from the English one.")

        # (b) Elaboration failures stop the site build without leaving output.
        out = root / "site"
        out.mkdir()
        expect([PYTHON, "verso/build_site.py", "--out", str(out)], root, "choose a fresh directory")
        out.rmdir()
        chapter = book / "Ch06.lean"
        for old, new, reason, message in [
            ("Chapter05.Observation.ok [((1, 3), [[4, 2, 0]])", "Chapter05.Observation.ok [((1, 3), [[4, 2, 1]])",
             "a changed leanOutput", "Didn't match"),
            ("        cases addMatrices a b <;> rfl", "        cases addMatrices a b",
             "an unfinished proof", "unsolved goals"),
        ]:
            with mutated(chapter, old, new):
                expect([PYTHON, "verso/build_site.py", "--out", str(out)], root, "ToyJaxBook/Ch06.lean", message)
            if out.exists() or leftovers(out):
                raise RuntimeError(f"failed build left output: {leftovers(out)}")
            print(f"Blocked: {reason} in Ch06.lean stops build_site.py, which leaves no directory.")


if __name__ == "__main__":
    main()
