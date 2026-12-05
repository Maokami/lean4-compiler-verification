"""Verify the first Lean chapter in a fresh working copy."""
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from check_exercise import exercise_ids

ROOT = Path(__file__).resolve().parent


def check_submission(copy, exercise, path, *expected, success=False, hidden_text=()):
    checker = "check_chapter01.py" if exercise.startswith("C01-") else "check_exercise.py"
    run = subprocess.run([sys.executable, checker, exercise, path],
                         cwd=copy, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if (run.returncode == 0) != success or not all(msg in run.stdout for msg in expected):
        raise RuntimeError(f"unexpected result for {path}\n{run.stdout}")
    if any(secret in run.stdout for secret in hidden_text):
        raise RuntimeError(f"answer leaked when checking {path}\n{run.stdout}")
    print(f"{exercise} {path}: {', '.join(expected)}")


def check_chapter01_submissions(copy):
    answers = copy / "answers"
    with TemporaryDirectory(dir=copy.parent) as storage:
        stored = Path(storage) / "answers"
        answers.rename(stored)
        try:
            subprocess.run(["lake", "build", "Chapter01"], cwd=copy, check=True)
            run_chapter01_cases(copy)
        finally:
            stored.rename(answers)
    print("Chapter 1 learner checks completed without the answers directory.")


def run_chapter01_cases(copy):
    for exercise in exercise_ids("01"):
        draft = f"My{exercise.replace('-', '')}.lean"
        shutil.copyfile(copy / f"exercises/01/{exercise}.lean", copy / draft)
        if exercise == "C01-PROBE":
            check_submission(copy, exercise, draft, "rectangle: use", "square: keep",
                             hidden_text=("[[-1], [0]]", "[[0, 2], [1, 3]]"))
        else:
            check_submission(copy, exercise, draft, "unsolved goals")

    calc = copy / "MyC01CALC.lean"
    calc_source = calc.read_text()
    check_submission(copy, "C01-CALC", calc.name, "The prediction in closedResult is incorrect.",
                     hidden_text=("[[2, 1, 0]]",))
    calc.write_text(calc_source.replace("((0, 0), [])", "((1, 3), [[2, 1, 0]])")
                    .replace("  done", "  decide"))
    check_submission(copy, "C01-CALC", calc.name, "C01-CALC PASS", success=True)

    goal = copy / "MyC01GOAL.lean"
    goal_source = goal.read_text()
    goal.write_text(goal_source.replace("  done", "  sorry"))
    check_submission(copy, "C01-GOAL", goal.name, "uses `sorry`")
    assumed = "axiom assumed (m : Matrix) : transpose (transpose (transpose m)) = transpose m"
    goal.write_text(goal_source.replace("theorem transpose_three", assumed + "\n\ntheorem transpose_three")
                    .replace("  done", "  exact assumed m"))
    check_submission(copy, "C01-GOAL", goal.name, "unapproved or missing axiom report")
    goal.write_text(goal_source.replace("  done", "  exact congrArg transpose (transpose_twice m)"))
    check_submission(copy, "C01-GOAL", goal.name, "C01-GOAL PASS", success=True)

    transfer = copy / "MyC01TRANSFER.lean"
    transfer.write_text(transfer.read_text().replace("(m : Matrix)", "").replace(" m", " sample")
                        .replace("  done", "  rfl"))
    check_submission(copy, "C01-TRANSFER", transfer.name, "Type mismatch")

    probe = copy / "MyC01PROBE.lean"
    alternative = """import Chapter01.Start

open Chapter01

def rectangle : Matrix := ⟨3, 1, fun i _ => Int.ofNat i.val - 3⟩
def square : Matrix := ⟨2, 2, fun i j => 10 * Int.ofNat i.val + Int.ofNat j.val⟩
def rectanglePrediction : (Nat × Nat) × List (List Int) := ((1, 3), [[-3, -2, -1]])
def squarePrediction : (Nat × Nat) × List (List Int) := ((2, 2), [[0, 10], [1, 11]])
"""
    probe.write_text(alternative)
    check_submission(copy, "C01-PROBE", probe.name, "C01-PROBE PASS", success=True)
    probe.write_text(alternative.replace("10 * Int.ofNat i.val", "Int.ofNat i.val"))
    check_submission(copy, "C01-PROBE", probe.name, "square: keep")
    probe.write_text(alternative.replace("⟨3, 1,", "⟨1, 1,"))
    check_submission(copy, "C01-PROBE", probe.name, "rectangle: use")
    probe.write_text(alternative.replace("[[0, 10], [1, 11]]", "[[0, 1], [10, 11]]"))
    check_submission(copy, "C01-PROBE", probe.name, "squarePrediction: check")


def main():
    with TemporaryDirectory() as directory:
        scratch = Path(directory)
        copy = scratch / "pilot"
        shutil.copytree(ROOT, copy, ignore=shutil.ignore_patterns(".lake", "render", "My*.lean", "site"))
        check_chapter01_submissions(copy)
        candidate = scratch / "candidate"
        subprocess.run([sys.executable, "build_book.py", "--chapter", "01", "--out", candidate],
                       cwd=copy, check=True)
        assert {path.name for path in candidate.iterdir()} == {f"{kind}01-{lang}.html"
                for kind in ("chapter", "hints", "solutions") for lang in ("ko", "en")}
        for page in candidate.iterdir():
            assert page.read_bytes() == (ROOT / "render" / page.name).read_bytes(), page.name
        print("Chapter 1: all six committed pages match the rebuilt pages.")


if __name__ == "__main__":
    main()
