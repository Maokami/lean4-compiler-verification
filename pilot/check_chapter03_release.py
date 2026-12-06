"""Verify the third Lean chapter in a fresh working copy."""
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from check_chapter01_release import check_submission

ROOT = Path(__file__).resolve().parent


def check_chapter03_submissions(copy):
    answers = copy / "answers"
    with TemporaryDirectory(dir=copy.parent) as storage:
        stored = Path(storage) / "answers"
        answers.rename(stored)
        try:
            subprocess.run(["lake", "build", "Chapter01", "Chapter03"], cwd=copy, check=True)
            run_chapter03_cases(copy)
            check_submission(copy, "C03-WORKSHOP", "exercises/03/C03-WORKSHOP.lean",
                             "unsolved goals", "mirror (mirror m)")
        finally:
            stored.rename(answers)
    print("Chapter 3 learner checks completed without the answers directory.")


def probe_submission():
    """Calculate two new witnesses from the public sample and the coordinate rules."""
    sample = [[3 * i + j - 2 for j in range(3)] for i in range(2)]
    transposed = [list(col) for col in zip(*sample)]
    duplicated = [[2 * entry for entry in row] for row in transposed]
    incremented = [[entry - 1 for entry in row] for row in transposed]
    return f"""import Chapter03.Start

open Chapter01 (Matrix)
open Chapter02 (Observation)

def sameShapeY : Matrix := ⟨3, 2, fun _ _ => -1⟩
def badShapeY : Matrix := ⟨3, 4, fun _ _ => 0⟩

def duplicateResult : Observation := .ok ((3, 2), {duplicated})
def sameShapePrediction : Observation × Observation :=
  (.ok ((3, 2), {incremented}), duplicateResult)
def badShapePrediction : Observation × Observation :=
  (.error (.shapeMismatch (3, 2) (3, 4)), duplicateResult)
"""


def run_chapter03_cases(copy):
    workshop = "C03-WORKSHOP"
    draft = copy / "My03Workshop.lean"
    starter = (copy / f"exercises/03/{workshop}.lean").read_text()
    shadow = """def mirror (m : Mobile) := m

theorem mirrorMirror (m : Mobile) : mirror (mirror m) = m := by rfl
"""
    draft.write_text("import Chapter03.Workshop\nopen Chapter03.Workshop (Mobile)\n" + shadow)
    check_submission(copy, workshop, draft.name, "Type mismatch", "Chapter03.Workshop.MirrorInvolution")
    proof = "  induction m <;> simp_all [mirror]"
    draft.write_text(starter.replace("  done", proof))
    check_submission(copy, workshop, draft.name, f"{workshop} PASS", success=True)

    probe = copy / "MyC03Probe.lean"
    shutil.copyfile(copy / "exercises/03/C03-PROBE.lean", probe)
    check_submission(copy, "C03-PROBE", probe.name, "sameShapeY: both", "badShapeY: the",
                     "sameShapePrediction: check", "badShapePrediction: check",
                     hidden_text=("[[-2, 1]", "(2, 2)"))

    alternative = probe_submission()
    probe.write_text(alternative.replace("⟨3, 2, fun _ _ => -1⟩", "Chapter01.transpose sample")
                     .replace("open Chapter01 (Matrix)", "open Chapter01 (Matrix sample)"))
    check_submission(copy, "C03-PROBE", probe.name, "sameShapeY: both")
    probe.write_text(alternative.replace("⟨3, 4, fun _ _ => 0⟩", "⟨3, 2, fun _ _ => 0⟩"))
    check_submission(copy, "C03-PROBE", probe.name, "badShapeY: the")
    probe.write_text(alternative.replace("(.error (.shapeMismatch (3, 2) (3, 4)), duplicateResult)",
                                         "(duplicateResult, duplicateResult)"))
    check_submission(copy, "C03-PROBE", probe.name, "badShapePrediction: check")
    probe.write_text(alternative)
    check_submission(copy, "C03-PROBE", probe.name, "C03-PROBE PASS", success=True)

    wrap = copy / "MyC03Wrap.lean"
    shutil.copyfile(copy / "exercises/03/C03-WRAP.lean", wrap)
    check_submission(copy, "C03-WRAP", wrap.name, "unsolved goals",
                     hidden_text=("rw [ihLeft, ihRight]", "simp only"))
    starter = wrap.read_text()
    wrap.write_text(starter.replace("  done", "  sorry"))
    check_submission(copy, "C03-WRAP", wrap.name, "uses `sorry`")

    narrow = """theorem eval_wrap (ρ : Env) :
    eval ρ (wrapVariables (.lit Chapter01.sample)) = eval ρ (.lit Chapter01.sample) := rfl
"""
    wrap.write_text(starter.split("theorem eval_wrap", 1)[0] + narrow)
    check_submission(copy, "C03-WRAP", wrap.name, "Type mismatch")

    proof = """  induction e with
  | lit m => rfl
  | var name =>
    exact congrArg (fun m => Except.ok (ε := Chapter02.EvalError) m) (transpose_twice (ρ name))
  | trans child ih =>
    simp only [wrapVariables, eval, ih]
  | add left right ihLeft ihRight =>
    simp only [wrapVariables, eval, ihLeft, ihRight]"""
    alternate_wrap = starter.replace("  done", proof)
    for hypothesis in ("ihLeft", "ihRight"):
        wrap.write_text(alternate_wrap.replace(f", {hypothesis}", ""))
        check_submission(copy, "C03-WRAP", wrap.name, "unsolved goals")
    wrap.write_text(alternate_wrap)
    check_submission(copy, "C03-WRAP", wrap.name, "C03-WRAP PASS", success=True)

    reporting_proof = alternate_wrap.replace("    simp only", "    simpa only")
    wrap.write_text(reporting_proof + "\n#print axioms eval_wrap\n")
    check_submission(copy, "C03-WRAP", wrap.name, "C03-WRAP PASS", success=True)
    unsupported = """axiom assumed_wrap (ρ : Env) (e : Expr) :
    eval ρ (wrapVariables e) = eval ρ e

theorem eval_wrap"""
    wrap.write_text(starter.replace("theorem eval_wrap", unsupported)
                    .replace("  done", "  exact assumed_wrap ρ e") + "\n#print axioms eval_wrap\n")
    check_submission(copy, "C03-WRAP", wrap.name, "unapproved or missing axiom report", "assumed_wrap")


def main():
    with TemporaryDirectory() as directory:
        scratch = Path(directory)
        copy = scratch / "pilot"
        shutil.copytree(ROOT, copy, ignore=shutil.ignore_patterns(".lake", "render", "My*.lean", "site"))
        check_chapter03_submissions(copy)
        candidate = scratch / "candidate"
        subprocess.run([sys.executable, "build_book.py", "--chapter", "03", "--out", candidate],
                       cwd=copy, check=True)
        assert {path.name for path in candidate.iterdir()} == {f"{kind}03-{lang}.html"
                for kind in ("chapter", "hints", "solutions") for lang in ("ko", "en")}
        for page in candidate.iterdir():
            assert page.read_bytes() == (ROOT / "render" / page.name).read_bytes(), page.name
        print("Chapter 3: all six committed pages match the rebuilt pages.")


if __name__ == "__main__":
    main()
