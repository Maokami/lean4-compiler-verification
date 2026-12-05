"""Check Project A from a fresh copy, including an independent learner solution."""
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from check_chapter01_release import check_submission

ROOT = Path(__file__).resolve().parent


def run_cases(copy):
    predict = "C06-PREDICT"
    draft = copy / "MyPredict.lean"
    starter = (copy / f"exercises/06/{predict}.lean").read_text()
    draft.write_text(starter)
    check_submission(copy, predict, draft.name, "saved:", "empty:", "wrongShape:")
    solution = starter.replace(".ok []", ".ok [((1, 3), [[2+2, 1+1, 0]]), Chapter01.view Chapter01.sample]", 1)
    solution = solution.replace(".ok []", ".error (.stackUnderflow (1+1))", 1)
    solution = solution.replace(".ok []", ".error (.eval (.shapeMismatch (2, 3) (3, 1)))")
    draft.write_text(solution.replace(", Chapter01.view Chapter01.sample", ""))
    check_submission(copy, predict, draft.name, "saved:")
    draft.write_text(solution.replace("(2, 3) (3, 1)", "(3, 1) (2, 3)"))
    check_submission(copy, predict, draft.name, "wrongShape:")
    draft.write_text(solution)
    check_submission(copy, predict, draft.name, f"{predict} PASS", success=True)

    resume = "C06-RESUME"
    draft = copy / "MyResume.lean"
    starter = (copy / f"exercises/06/{resume}.lean").read_text()
    draft.write_text(starter)
    check_submission(copy, resume, draft.name, "unsolved goals")
    solution = starter.replace("++ [.transpose]", "++ [.transpose] ++ k").replace(
        "  done", "  simp only [program, List.append_assoc, List.cons_append, List.nil_append, optimized_correct, h]\n"
        "  rfl")
    draft.write_text(solution.replace("++ [.transpose] ++ k", "++ [.transpose]"))
    check_submission(copy, resume, draft.name, "error:")
    draft.write_text(solution.replace("    (s : Stack) (k : List Instr)", "    (k : List Instr)")
                     .replace(" k) s =", " k) [] =").replace(" :: s)", " :: [])"))
    check_submission(copy, resume, draft.name, "Application type mismatch")
    draft.write_text(starter.replace("  done", "  sorry"))
    check_submission(copy, resume, draft.name, "uses `sorry`")
    draft.write_text(solution)
    check_submission(copy, resume, draft.name, f"{resume} PASS", success=True)

    # Check the pre-certificate answer and the reviewer’s split on the suffix.
    prefix = "compile (walk cancelPair e)"
    canonical = starter.replace("++ [.transpose]", "++ (.transpose :: k)").replace(
        "  done", "  unfold program\n  rw [optimized_correct, h]\n  rfl")
    draft.write_text(canonical)
    check_submission(copy, resume, draft.name, f"{resume} PASS", success=True)
    branches = starter.replace(f"  {prefix} ++ [.transpose]", f"""  match k with
  | [] => {prefix} ++ [.transpose]
  | i :: rest => {prefix} ++ (.transpose :: i :: rest)""").replace(
        "  done", "  cases k <;> unfold program <;> rw [optimized_correct, h] <;> rfl")
    draft.write_text(branches)
    check_submission(copy, resume, draft.name, f"{resume} PASS", success=True)

    # A successful run alone cannot distinguish three transposes from one.
    extra = canonical.replace("++ (.transpose :: k)", "++ (.transpose :: .transpose :: .transpose :: k)")
    draft.write_text(extra.replace("  rfl", """  change run ρ k (transpose (transpose (transpose m)) :: s) = _
  rw [Chapter01.transpose_twice]"""))
    check_submission(copy, resume, draft.name, "program_code: prove the generated instruction list")

    # Here program inspects the expression. The learner supplies the list proof.
    code_law = f"""theorem program_code (e : Expr) (k : List Instr) :
    program e k = {prefix} ++ (.transpose :: k) := by
  cases e <;> rfl

"""
    expr_cases = f"""  match e with
  | .lit m => [.push m, .transpose] ++ k
  | other => compile (walk cancelPair other) ++ (.transpose :: k)"""
    certified = starter.replace(f"  {prefix} ++ [.transpose]", expr_cases).replace(
        "\ntheorem resume", "\n" + code_law + "theorem resume").replace(
        "  done", "  rw [program_code, optimized_correct, h]\n  rfl")
    draft.write_text(certified)
    check_submission(copy, resume, draft.name, f"{resume} PASS", success=True)
    # Only the instruction certificate depends on the unapproved axiom.
    assumed = canonical.replace("\ntheorem resume", "\naxiom unjustified : False\n\n"
                                + code_law.replace("cases e <;> rfl", "exact unjustified.elim")
                                + "theorem resume")
    draft.write_text(assumed)
    check_submission(copy, resume, draft.name, "unapproved or missing axiom report for c06CheckedProgram")


def check_chapter06_submissions(copy):
    answers = copy / "answers"
    with TemporaryDirectory(dir=copy.parent) as storage:
        stored = Path(storage) / "answers"
        answers.rename(stored)
        try:
            subprocess.run(["lake", "build", "Chapter06"], cwd=copy, check=True)
            run_cases(copy)
            check_submission(copy, "C06-WORKSHOP", "exercises/06/C06-WORKSHOP.lean",
                             "unsolved goals", "setup ++ (compile")
        finally:
            stored.rename(answers)


def main():
    with TemporaryDirectory() as directory:
        scratch = Path(directory)
        copy = scratch / "pilot"
        shutil.copytree(ROOT, copy, ignore=shutil.ignore_patterns(".lake", "render", "My*.lean", "site"))
        check_chapter06_submissions(copy)
        candidate = scratch / "candidate"
        subprocess.run([sys.executable, "build_book.py", "--chapter", "06", "--out", candidate],
                       cwd=copy, check=True)
        assert {p.name for p in candidate.iterdir()} == {f"{kind}06-{lang}.html"
                for kind in ("chapter", "hints", "solutions") for lang in ("ko", "en")}
        for page in candidate.iterdir():
            assert page.read_bytes() == (ROOT / "render" / page.name).read_bytes(), page.name
        print("Chapter 6: all six committed pages match.")


if __name__ == "__main__":
    main()
