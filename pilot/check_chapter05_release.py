"""Verify the fifth Lean chapter in a fresh working copy."""
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from check_chapter01_release import check_submission

ROOT = Path(__file__).resolve().parent
EXAMPLES = """import Chapter05.Core

open Chapter01 (column sample view)
open Chapter02 (inputs)
open Chapter05 (Instr run observeStack)

def ρ := inputs sample column
def leftFails : List Instr := [.load "x", .load "y", .add]
def rightFails : List Instr := [.load "y", .load "x", .add]

#guard observeStack (run ρ [] [column, sample]) = .ok [view column, view sample]
#guard observeStack (run ρ [.transpose] []) = .error (.stackUnderflow 1)
#guard observeStack (run ρ [.add] []) = .error (.stackUnderflow 2)
#guard observeStack (run ρ [] []) = .ok []
#guard observeStack (run ρ rightFails []) = .error (.eval (.shapeMismatch (3, 1) (2, 3)))
#guard observeStack (run ρ (leftFails ++ rightFails) []) =
  .error (.eval (.shapeMismatch (2, 3) (3, 1)))
"""


def check_chapter05_submissions(copy):
    answers = copy / "answers"
    with TemporaryDirectory(dir=copy.parent) as storage:
        stored = Path(storage) / "answers"
        answers.rename(stored)
        try:
            subprocess.run(["lake", "build", "Chapter05"], cwd=copy, check=True)
            subprocess.run(["lake", "env", "lean", "--stdin"],
                           input=EXAMPLES, text=True, cwd=copy, check=True)
            run_chapter05_cases(copy)
            check_submission(copy, "C05-WORKSHOP", "exercises/05/C05-WORKSHOP.lean",
                             "unsolved goals", "book (xs ++ ys)")
        finally:
            stored.rename(answers)
    print("Chapter 5 learner checks completed without the answers directory.")


def run_chapter05_cases(copy):
    workshop = "C05-WORKSHOP"
    draft = copy / "My05Workshop.lean"
    starter = (copy / f"exercises/05/{workshop}.lean").read_text()
    shadow = """def book (_ : List Nat) (s : Nat) : Except String Nat := .ok s

theorem batch (xs ys : List Nat) (s : Nat) :
    book (xs ++ ys) s = (book xs s >>= book ys) := by rfl
"""
    draft.write_text("import Chapter05.Workshop\n" + shadow)
    check_submission(copy, workshop, draft.name, "Type mismatch", "Chapter05.Workshop.BatchAppend")
    # Omitting the import must not let a submission define the expected type itself.
    draft.write_text("abbrev Chapter05.Workshop.BatchAppend := True\ntheorem batch : True := trivial\n")
    check_submission(copy, workshop, draft.name, "Chapter05.Workshop.BatchAppend", "already")
    proof = """  induction xs generalizing seats with
  | nil => rfl
  | cons n ns ih =>
    by_cases fits : n ≤ seats
    · simpa only [List.cons_append, book, if_pos fits] using ih (seats - n)
    · simp only [List.cons_append, book, if_neg fits]
      rfl"""
    draft.write_text(starter.replace("  done", proof))
    check_submission(copy, workshop, draft.name, f"{workshop} PASS", success=True)

    probe = "C05-PROBE"
    draft = copy / "MyC05Probe.lean"
    shutil.copyfile(copy / f"exercises/05/{probe}.lean", draft)
    check_submission(copy, probe, draft.name, "shortPrediction:", "mismatchPrediction:",
                     "repairedPrediction:", hidden_text=("[[4], [2], [0]]", "shapeMismatch (3, 1)"))
    starter = draft.read_text()
    alternative = starter.replace("shortPrediction : Observation := .ok []",
                                  "shortPrediction : Observation := .error (.stackUnderflow (1 + 1))")
    alternative = alternative.replace("mismatchPrediction : Observation := .ok []",
                                      "mismatchPrediction : Observation := "
                                      ".error (.eval (.shapeMismatch (3, 1) (3, 2)))")
    alternative = alternative.replace("repairedPrediction : Observation := .ok []",
                                      "repairedPrediction : Observation := "
                                      ".ok [((3, 1), [2, 1, 0].map fun n => [n + n])]")
    draft.write_text(alternative.replace("(3, 1) (3, 2)", "(3, 2) (3, 1)"))
    check_submission(copy, probe, draft.name, "mismatchPrediction:")
    draft.write_text(alternative.replace("n + n", "n + 1"))
    check_submission(copy, probe, draft.name, "repairedPrediction:")
    draft.write_text(alternative)
    check_submission(copy, probe, draft.name, f"{probe} PASS", success=True)

    transfer = "C05-TRANSFER"
    draft = copy / "MyC05Transfer.lean"
    shutil.copyfile(copy / f"exercises/05/{transfer}.lean", draft)
    check_submission(copy, transfer, draft.name, "prepare:", "combine:",
                     hidden_text=("[[4], [2], [0]]", "[[1, 1, 1]]"))
    starter = draft.read_text().replace("open Chapter01 (column)", "open Chapter01 (column transpose)")
    alternative = starter.replace(
        "prepare : List Instr := []",
        'prepare : List Instr := [.load "x", .transpose, .push (transpose column), .transpose]',
    ).replace("combine : List Instr := []", "combine : List Instr := [.add]")
    draft.write_text(alternative.replace(".load \"x\", .transpose", ".push column", 1))
    check_submission(copy, transfer, draft.name, "what the suffix receives for a different input")
    draft.write_text(alternative.replace(":= [.add]", ":= [.add, .add]"))
    check_submission(copy, transfer, draft.name, "combine: check the sum")
    draft.write_text(alternative.replace(":= [.add]", ":= sorry"))
    check_submission(copy, transfer, draft.name, "uses `sorry`")

    extra_add = starter.replace("open Chapter01 (column transpose)",
                                "open Chapter01 (Matrix column transpose)").replace(
        "def prepare : List Instr := []",
        'def zeroColumn : Matrix := ⟨3, 1, fun _ _ => 0⟩\n'
        'def prepare : List Instr := [.load "x", .transpose, .push zeroColumn, .add, .push column]',
    ).replace("combine : List Instr := []", "combine : List Instr := [.add]")
    draft.write_text(extra_add)
    check_submission(copy, transfer, draft.name, "leave all add instructions to combine",
                     "keep both operands and the saved stack even when the shapes differ")
    draft.write_text(extra_add.replace(".push zeroColumn, .add, .push column",
                                       ".push column, .push zeroColumn, .add"))
    check_submission(copy, transfer, draft.name, "leave all add instructions to combine",
                     hidden_text=("keep both operands and the saved stack even when the shapes differ",))

    draft.write_text(alternative)
    check_submission(copy, transfer, draft.name, f"{transfer} PASS", success=True)
    draft.write_text(alternative.replace(":= [.add]", ":= [.add, .transpose, .transpose]"))
    check_submission(copy, transfer, draft.name, f"{transfer} PASS", success=True)


def main():
    with TemporaryDirectory() as directory:
        scratch = Path(directory)
        copy = scratch / "pilot"
        shutil.copytree(ROOT, copy, ignore=shutil.ignore_patterns(".lake", "render", "My*.lean", "site"))
        check_chapter05_submissions(copy)
        candidate = scratch / "candidate"
        subprocess.run([sys.executable, "build_book.py", "--chapter", "05", "--out", candidate],
                       cwd=copy, check=True)
        assert {path.name for path in candidate.iterdir()} == {f"{kind}05-{lang}.html"
                for kind in ("chapter", "hints", "solutions") for lang in ("ko", "en")}
        for page in candidate.iterdir():
            assert page.read_bytes() == (ROOT / "render" / page.name).read_bytes(), page.name
        print("Chapter 5: all six committed pages match the rebuilt pages.")


if __name__ == "__main__":
    main()
