"""Every unchanged starter file must fail its checker, whatever else lies in the project.

In a copy of pilot/ (tests/lean/workspace.py, without the book) each starter in
exercises/NN/ is checked by check_exercise.py exactly as a reader would run it.
A starter still contains `sorry`, so the verdict must be FAIL and never PASS. A leftover
reader draft that declares an axiom must not change a verdict: the checker reads only
the submission it is given, so the output stays the same with and without the draft.
"""
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "verso"))
from book_lean import CHAPTERS as NUMBERS  # noqa: E402
CHAPTERS = [f"{n:02}" for n in NUMBERS]
LEFTOVER = "MyExercise.lean"


def run_checker(copy, exercise, draft):
    run = subprocess.run([sys.executable, "check_exercise.py", exercise, draft],
                         cwd=copy, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return run.returncode, run.stdout


def check_starters(copy):
    for chapter in CHAPTERS:
        subprocess.run(["lake", "build", f"Chapter{chapter}"], cwd=copy, check=True)
    leftover = copy / LEFTOVER
    count = 0
    for chapter in CHAPTERS:
        starters = sorted((copy / "exercises" / chapter).glob("*.lean"))
        if not starters:
            raise RuntimeError(f"no starter files in exercises/{chapter}")
        for position, starter in enumerate(starters):
            exercise = starter.stem
            draft = f"My{exercise.replace('-', '')}.lean"
            (copy / draft).write_bytes(starter.read_bytes())
            leftover.write_text("axiom readerDraft : False\n")
            code, output = run_checker(copy, exercise, draft)
            if code == 0 or f"{exercise} FAIL" not in output or f"{exercise} PASS" in output:
                raise RuntimeError(f"the unchanged starter {starter.name} must fail its checker\n{output}")
            if position == 0:
                leftover.unlink()
                if run_checker(copy, exercise, draft) != (code, output):
                    raise RuntimeError(f"a leftover draft with an axiom changed the check of {exercise}")
            (copy / draft).unlink()
            count += 1
    leftover.unlink(missing_ok=True)
    return count


if __name__ == "__main__":
    from tempfile import TemporaryDirectory
    from workspace import copy_workspace
    with TemporaryDirectory() as directory:
        print(f"{check_starters(copy_workspace(Path(directory)))} unchanged starters fail their checkers.")
