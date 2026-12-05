"""Verify the fourth Lean chapter in a fresh working copy."""
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from check_chapter01_release import check_submission

ROOT = Path(__file__).resolve().parent
EXAMPLES = """import Chapter04.Complete

open Chapter01 (sample column)
open Chapter02 (Expr Observation observe inputs)
open Chapter04 (walk cancelPair)

def wrappedFailure : Expr := .trans (.trans (.add (.var "x") (.var "y")))
def failedResult := Observation.error (.shapeMismatch (2, 3) (3, 1))
def ρ := inputs sample column

#guard observe ρ wrappedFailure = failedResult
#guard observe ρ (walk cancelPair wrappedFailure) = failedResult

def leftFailure : Expr := .trans (.trans (.add (.var "y") (.var "x")))
def bothFail : Expr := .add leftFailure wrappedFailure

#guard observe ρ (walk cancelPair bothFail) = .error (.shapeMismatch (3, 1) (2, 3))
"""


def check_chapter04_submissions(copy):
    answers = copy / "answers"
    with TemporaryDirectory(dir=copy.parent) as storage:
        stored = Path(storage) / "answers"
        answers.rename(stored)
        try:
            subprocess.run(["lake", "build", "Chapter04"], cwd=copy, check=True)
            subprocess.run(["lake", "env", "lean", "--stdin"],
                           input=EXAMPLES, text=True, cwd=copy, check=True)
            run_chapter04_cases(copy)
            check_submission(copy, "C04-WORKSHOP", "exercises/04/C04-WORKSHOP.lean",
                             "unsolved goals", "simplify (Tag.fee")
        finally:
            stored.rename(answers)
    # Both implementations prove tagRule. Only one preserves the positive-fee node.
    solution = (answers / "04/C04-WORKSHOP.lean").read_text()
    flattened = solution.replace("| t => t", "| t => .price (cost t)")
    draft = copy / "My04Workshop.lean"
    draft.write_text(flattened + "\nexample : simplify (.fee 2 (.price 3)) = .price 5 := rfl\n")
    check_submission(copy, "C04-WORKSHOP", draft.name, "preserve plain price tags")
    print("Chapter 4 learner checks completed without the answers directory.")


def run_chapter04_cases(copy):
    exercise = "C04-LITERAL"
    draft = copy / "MyC04Literal.lean"
    shutil.copyfile(copy / f"exercises/04/{exercise}.lean", draft)
    check_submission(copy, exercise, draft.name, "unsolved goals", "produce a literal node",
                     "existing pair rule", hidden_text=("cancelPair_value", "[[-2, 1]"))
    starter = draft.read_text()
    draft.write_text(starter.replace("  done", "  sorry"))
    check_submission(copy, exercise, draft.name, "uses `sorry`")

    nothing_new = starter.replace(":= .trans child", ":= cancelPair child")
    draft.write_text(nothing_new.replace("  done", "  exact Chapter04.fold_value ρ e"))
    check_submission(copy, exercise, draft.name, "produce a literal node")

    definition = """def foldLiteral (child : Expr) : Expr :=
  match child with
  | .lit m => .lit (transpose m)
  | other => cancelPair other"""
    alternative = starter.replace("def foldLiteral (child : Expr) : Expr := .trans child", definition)
    draft.write_text(alternative.replace(".lit (transpose m)", ".lit m").replace("  done", "  sorry"))
    check_submission(copy, exercise, draft.name, "check the shape and entries")
    no_pair = alternative.replace("| other => cancelPair other", "| other => .trans other")
    local_proof = "  apply walk_value\n  intro child\n  cases child <;> rfl"
    draft.write_text(no_pair.replace("  done", local_proof))
    check_submission(copy, exercise, draft.name, "existing pair rule")

    narrow = """theorem foldLiteral_value (ρ : Env) :
    eval ρ (walk foldLiteral (.lit Chapter01.sample)) = eval ρ (.lit Chapter01.sample) := rfl
"""
    draft.write_text(alternative.split("theorem foldLiteral_value", 1)[0] + narrow)
    check_submission(copy, exercise, draft.name, "Type mismatch")
    alternative_proof = """  apply walk_value
  intro child
  cases child <;> simp only [foldLiteral, Chapter04.cancelPair_value] <;> rfl"""
    draft.write_text(alternative.replace("  done", alternative_proof))
    check_submission(copy, exercise, draft.name, f"{exercise} PASS", success=True)


def main():
    with TemporaryDirectory() as directory:
        scratch = Path(directory)
        copy = scratch / "pilot"
        shutil.copytree(ROOT, copy, ignore=shutil.ignore_patterns(".lake", "render", "My*.lean", "site"))
        check_chapter04_submissions(copy)
        candidate = scratch / "candidate"
        subprocess.run([sys.executable, "build_book.py", "--chapter", "04", "--out", candidate],
                       cwd=copy, check=True)
        assert {path.name for path in candidate.iterdir()} == {f"{kind}04-{lang}.html"
                for kind in ("chapter", "hints", "solutions") for lang in ("ko", "en")}
        for page in candidate.iterdir():
            assert page.read_bytes() == (ROOT / "render" / page.name).read_bytes(), page.name
        print("Chapter 4: all six committed pages match the rebuilt pages.")


if __name__ == "__main__":
    main()
