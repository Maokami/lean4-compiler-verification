"""Verify the second Lean chapter in a fresh working copy."""
from html import unescape
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from check_chapter01_release import check_submission

ROOT = Path(__file__).resolve().parent
EXAMPLES = """import Chapter02.Core

open Chapter01 (Matrix sample)
open Chapter02

def emptyRows (cols : Nat) : Matrix :=
  ⟨0, cols, fun i _ => Fin.elim0 i⟩

#guard observe (inputs sample sample) (.add (.lit (emptyRows 3)) (.lit (emptyRows 3))) =
    .ok ((0, 3), [])
#guard observe (inputs sample sample) (.add (.lit (emptyRows 3)) (.lit (emptyRows 2))) =
    .error (.shapeMismatch (0, 3) (0, 2))

-- The two child errors differ. Addition keeps the first one.
def badLeft : Expr := .add (.lit (emptyRows 3)) (.lit sample)
def badRight : Expr := .add (.lit sample) (.lit (emptyRows 2))

#guard observe (inputs sample sample) (.add badLeft badRight) =
    .error (.shapeMismatch (0, 3) (2, 3))
#guard observe (inputs sample sample) (.add (.lit sample) badRight) =
    .error (.shapeMismatch (2, 3) (0, 2))
"""


def check_chapter02_submissions(copy):
    answers = copy / "answers"
    with TemporaryDirectory(dir=copy.parent) as storage:
        stored = Path(storage) / "answers"
        answers.rename(stored)
        try:
            subprocess.run(["lake", "build", "Chapter02"], cwd=copy, check=True)
            subprocess.run(["lake", "env", "lean", "--stdin"],
                           input=EXAMPLES, text=True, cwd=copy, check=True)
            run_chapter02_cases(copy)
            check_parcel_attempt(copy)
            check_submission(copy, "C02-WORKSHOP", "exercises/02/C02-WORKSHOP.lean",
                             "unsolved goals", "route (Except.ok")
        finally:
            stored.rename(answers)
    print("Chapter 2 learner checks completed without the answers directory.")


def check_parcel_attempt(copy):
    starter = (copy / "exercises/02/C02-WORKSHOP.lean").read_text()
    draft = copy / "My02Workshop.lean"
    for lang in ("ko", "en"):
        manuscript = (copy / f"book/02/{lang}.html").read_text()
        workshop = manuscript.split('id="C02-WORKSHOP"', 1)[1]
        attempt = unescape(workshop.split("<pre><code>", 1)[1].split("</code></pre>", 1)[0])
        partial = starter.replace("  done", attempt)
        draft.write_text(partial)
        check_submission(copy, "C02-WORKSHOP", draft.name, "Tactic `rfl` failed",
                         "case left", "case right")
        draft.write_text(partial.replace("  lookup\n", "  lookup.map (· + 1)\n"))
        check_submission(copy, "C02-WORKSHOP", draft.name, "unsolved goals", "case right",
                         "route (Except.error msg)", hidden_text=("case left",))


def run_chapter02_cases(copy):
    probe = copy / "MyC02Probe.lean"
    shutil.copyfile(copy / "exercises/02/C02-PROBE.lean", probe)
    check_submission(copy, "C02-PROBE", probe.name, "rowMismatch: change",
                     "colMismatch: change", "rowPrediction: check", "colPrediction: check",
                     hidden_text=("(4, 3)", "(2, 1)"))

    alternative_probe = """import Chapter02.Core

open Chapter01 (Matrix)
open Chapter02 (Observation)

def rowMismatch : Matrix := ⟨1, 3, fun _ _ => 7⟩
def colMismatch : Matrix := ⟨2, 4, fun _ _ => -3⟩

def rowPrediction : Observation := .error (.shapeMismatch (1, 3) (2, 3))
def colPrediction : Observation := .error (.shapeMismatch (2, 4) (2, 3))
"""
    probe.write_text(alternative_probe.replace("⟨1, 3,", "⟨1, 4,"))
    check_submission(copy, "C02-PROBE", probe.name, "rowMismatch: change")
    probe.write_text(alternative_probe.replace("⟨2, 4,", "⟨1, 4,"))
    check_submission(copy, "C02-PROBE", probe.name, "colMismatch: change")
    probe.write_text(alternative_probe.replace(".shapeMismatch (2, 4) (2, 3)",
                                               ".shapeMismatch (2, 3) (2, 4)"))
    check_submission(copy, "C02-PROBE", probe.name, "colPrediction: check")
    probe.write_text(alternative_probe)
    check_submission(copy, "C02-PROBE", probe.name, "C02-PROBE PASS", success=True)

    trace = copy / "MyC02Trace.lean"
    shutil.copyfile(copy / "exercises/02/C02-TRACE.lean", trace)
    check_submission(copy, "C02-TRACE", trace.name, "practiceTree: check",
                     "traceA: check", "traceB: check", hidden_text=("[[-4, 2]", "(3, 1) (2, 3)"))

    alternative_trace = """import Chapter02.Core

open Chapter02

def practiceTree : Expr :=
  let x := Expr.var "x"
  .trans (.add x (.var "y"))

def original : Observation := .ok ((2, 3), [[-2, -1, 0], [1, 2, 3]])

def traceA : List Observation :=
  [.ok ((3, 2), [[-2 * 2, 2], [-2, 4], [0, 6]]),
   .ok ((2, 3), [[-4, -2, 0], [2, 4, 6]])] ++ [original, original]

def traceB : List Observation :=
  let failure : Observation := .error (.shapeMismatch (3, 1) (2, 3))
  [failure, failure, .ok ((3, 1), [[2], [1], [0]]), original]
"""
    trace.write_text(alternative_trace.replace('.add x (.var "y")', '.add (.var "y") x'))
    check_submission(copy, "C02-TRACE", trace.name, "practiceTree: check")
    trace.write_text(alternative_trace.replace("[-2 * 2, 2]", "[-2, 2]"))
    check_submission(copy, "C02-TRACE", trace.name, "traceA: check")
    trace.write_text(alternative_trace.replace("[failure, failure,", "[original, failure,"))
    check_submission(copy, "C02-TRACE", trace.name, "traceB: check")
    trace.write_text(alternative_trace.replace('let x := Expr.var "x"', "let x : Expr := by sorry"))
    check_submission(copy, "C02-TRACE", trace.name, "uses `sorry`")
    trace.write_text(alternative_trace)
    check_submission(copy, "C02-TRACE", trace.name, "C02-TRACE PASS", success=True)


def main():
    with TemporaryDirectory() as directory:
        scratch = Path(directory)
        copy = scratch / "pilot"
        shutil.copytree(ROOT, copy, ignore=shutil.ignore_patterns(".lake", "render", "My*.lean", "site"))
        check_chapter02_submissions(copy)
        candidate = scratch / "candidate"
        subprocess.run([sys.executable, "build_book.py", "--chapter", "02", "--out", candidate],
                       cwd=copy, check=True)
        assert {path.name for path in candidate.iterdir()} == {f"{kind}02-{lang}.html"
                for kind in ("chapter", "hints", "solutions") for lang in ("ko", "en")}
        for page in candidate.iterdir():
            assert page.read_bytes() == (ROOT / "render" / page.name).read_bytes(), page.name
        print("Chapter 2: all six committed pages match the rebuilt pages.")


if __name__ == "__main__":
    main()
