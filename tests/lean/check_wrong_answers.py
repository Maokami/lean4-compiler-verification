"""Plausible wrong answers fail their checks, without the failure showing the answer.

Usage: python3 tests/lean/check_wrong_answers.py   (or through tests/lean/check_submissions.py)

Each case starts from the book's solution of one exercise, assembled as verso/check_learner.py
does it (starter header + the ```lean -keep``` block of the `sol-ID` section), and replaces
part of it with the mistake that the exercise text warns about. The submission goes through
pilot/check_exercise.py in a copy of pilot/ without the book (tests/lean/workspace.py), and

* a wrong answer must FAIL, print each `expected` fragment (the check's own message
  where it has one) and print none of the `hidden` texts (the correct answer);
* no case may rely on an explicit `sorry`: the mistake alone must decide the verdict;
* the cases marked `passes` are correct answers written differently from the book,
  so the checks are not stricter than the exercise.

The bypass cases drop the import and define the names that the check uses; the check's
own `import ChapterNN` line must make them collide with the trusted definitions.
A replacement whose target is missing from the book solution stops the test, so a
changed solution shows up here instead of silently testing nothing.
"""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "verso"))
from book_lean import CHAPTERS, chapter_path, solutions, starter_header  # noqa: E402

SORRY = "uses `sorry`"


def case(exercise, label, edits=(), expected=(), hidden=(), text=None, passes=False):
    return dict(exercise=exercise, label=label, edits=edits, expected=expected, hidden=hidden,
                text=text, passes=passes)


SHALLOW_SNOPAIR = """def SNoPair : SExpr → Prop
  | .lit _ | .var _ => True
  | .add l r => SNoPair l ∧ SNoPair r
  | .trans (.trans _) => False
  | .trans e => SNoPair e
  | .scale _ (.trans (.trans _)) => False
  | .scale _ _ => True
"""
# The reviewer's reproduction: with the shallow clause, sopt_normal needs a case split.
SHALLOW_SOPT = """  | scale a c ih =>
    show SNoPair (SExpr.scale a (swalk scancel c))
    revert ih
    generalize swalk scancel c = t
    intro ih
    match t, ih with
    | .trans (.trans _), ih => exact ih.elim
    | .trans (.lit _), _ => trivial
    | .trans (.var _), _ => trivial
    | .trans (.add _ _), _ => trivial
    | .trans (.scale _ _), _ => trivial
    | .lit _, _ => trivial
    | .var _, _ => trivial
    | .add _ _, _ => trivial
    | .scale _ _, _ => trivial
"""

BYPASS_CALC = """namespace Chapter01
def D : Nat := 0
def transpose (n : Nat) : Nat := n
def view (_ : Nat) : (Nat × Nat) × List (List Int) := ((0, 0), [])
end Chapter01

open Chapter01

def ex1 : (Nat × Nat) × List (List Int) := ((0, 0), [])

theorem ex1_check : view (transpose D) = ex1 := rfl
"""

BYPASS_PROBE = """namespace Chapter01
structure Matrix where
  rows : Nat
  cols : Nat
end Chapter01

namespace Chapter02
open Chapter01
inductive EvalError where
  | shapeMismatch (left right : Nat × Nat)
inductive Expr where
  | lit (m : Matrix)
  | add (l r : Expr)
def ρA : Unit := ()
def A : Matrix := ⟨2, 3⟩
def observe (_ : Unit) : Expr → Except EvalError Unit
  | .add (.lit a) (.lit b) => .error (.shapeMismatch (a.rows, a.cols) (b.rows, b.cols))
  | _ => .ok ()
end Chapter02

open Chapter01 (Matrix)
open Chapter02

def rowOnly : Matrix := ⟨3, 3⟩
def colOnly : Matrix := ⟨2, 1⟩

theorem row_mismatch :
    observe ρA (.add (.lit A) (.lit rowOnly)) = .error (.shapeMismatch (2, 3) (3, 3)) := rfl

theorem col_mismatch :
    observe ρA (.add (.lit A) (.lit colOnly)) = .error (.shapeMismatch (2, 3) (2, 1)) := rfl
"""

CASES = [
    # Chapter 0
    case("C00-EVAL", "eval₁ without the swap",
         [("def eval₁ : Shape := (4, 6)", "def eval₁ : Shape := (6, 4)")],
         ["eval₁: entries (2, 3)를 먼저 계산하고 두 성분을 맞바꾼다"], ["(4, 6)", "eval₁ = (4"]),
    case("C00-RFL", "l ++ [] read as closing by rfl",
         [("def closesByRfl : List Bool := [true, true, false, false]",
           "def closesByRfl : List Bool := [true, true, true, false]")],
         ["closesByRfl: 양변을 정의대로 계산해 같은 항에 닿는지 다시 본다"],
         ["[true, true, false, false]"]),
    case("C00-LOGIC", "logic₃ without rewriting s",
         [("  rw [hs]\n  exact (isSquare_swap t).mpr ht", "  exact (isSquare_swap t).mpr ht")],
         ["Type mismatch"]),
    case("C00-OMEGA", "omega₁ before unfolding entries",
         [("  simp only [entries]\n  omega", "  omega")],
         ["omega could not prove the goal"]),
    case("C00-APPLY", "apply₁ closed by h without turning the equation around",
         [("  apply Eq.symm\n  exact h", "  exact h")],
         ["Type mismatch"]),
    case("C00-SIMP", "simp₂ without entries_swap",
         [("    entries_swap, Nat.add_zero]", "    Nat.add_zero]")],
         ["unsolved goals"]),
    # Chapter 1
    case("C01-CALC", "τ(D) written as D itself (shape not swapped)",
         [("((1, 3), [[2, 1, 0]])", "((3, 1), [[2], [1], [0]])")],
         ["ex1: τ(D)의 모양과 행을 다시 계산한다"], ["(1, 3)", "[[2, 1, 0]]"]),
    case("C01-CALC", "bypass: no import, own Chapter01.view", text=BYPASS_CALC,
         expected=["Chapter01.D", "already been declared"]),
    case("C01-PROBE", "symmetric m₃ cannot expose the fake by an entry",
         [("fun i j => Int.ofNat (3 * i.val + j.val)", "fun i j => Int.ofNat (i.val + j.val)"),
          ("(((2, 2), [[0, 3], [1, 4]]), ((2, 2), [[0, 1], [3, 4]]))",
           "(((2, 2), [[0, 1], [1, 2]]), ((2, 2), [[0, 1], [1, 2]]))")],
         ["m₃: 모양은 같고 행이 달라야 한다"], ["[[0, 3], [1, 4]]", "3 * i.val"]),
    case("C01-PROBE", "m₁ is P from the text",
         [("def m₁ : Matrix := ⟨1, 1, fun _ _ => 5⟩", "def m₁ : Matrix := P"),
          ("(((1, 1), [[5]]), ((1, 1), [[5]]))", "(((2, 2), [[0, 1], [1, 2]]), ((2, 2), [[0, 1], [1, 2]]))")],
         ["m₁: once와 twice가 같고 P와 다른 입력이어야 한다"], ["[[5]]"]),
    case("C01-GOAL", "statement replaced by Theorem 1.5 (a) itself",
         [("transpose (transpose (transpose m)) = transpose m := transpose_twice (transpose m)",
           "transpose (transpose m) = m := transpose_twice m")],
         ["Type mismatch\n  transpose_three"], ["transpose_twice (transpose m)"]),
    case("C01-COORD", "proved for the matrix D only",
         [("theorem coordinate (m : Matrix) (i : Fin m.rows) (j : Fin m.cols) :\n"
           "    (transpose (transpose m)).entry i j = m.entry i j := rfl",
           "theorem coordinate (i : Fin D.rows) (j : Fin D.cols) :\n"
           "    (transpose (transpose D)).entry i j = D.entry i j := rfl")],
         ["in the application\n  coordinate m"]),
    case("C01-VALUE", "Theorem 1.5 (b) applied to e instead of T(e)",
         [("value_trans_trans ρ (.trans e)", "value_trans_trans ρ e")],
         ["Type mismatch"], ["value_trans_trans ρ (.trans e)"]),
    case("C01-SCALE", "the scale line forgets the factor",
         [("| .scale a e => scaleMatrix a (svalue ρ e)", "| .scale _ e => svalue ρ e")],
         ["The .scale line does not give the value of the child e multiplied by a."],
         ["scaleMatrix a (svalue ρ e)"]),
    case("C01-SCALE", "the scale line also transposes",
         [("| .scale a e => scaleMatrix a (svalue ρ e)",
           "| .scale a e => scaleMatrix a (transpose (svalue ρ e))")],
         ["The .scale line does not give the value of the child e multiplied by a."],
         ["scaleMatrix a (svalue ρ e)"]),
    case("C01-SCALE", "correct, written with two transposes", passes=True,
         edits=[("| .scale a e => scaleMatrix a (svalue ρ e)",
                 "| .scale a e => scaleMatrix a (transpose (transpose (svalue ρ e)))")]),
    case("C01-SWAP", "transpose_scale proved for the factor 2 only",
         [("theorem transpose_scale (a : Int) (m : Matrix) :\n"
           "    transpose (scaleMatrix a m) = scaleMatrix a (transpose m) := rfl",
           "theorem transpose_scale (m : Matrix) :\n"
           "    transpose (scaleMatrix 2 m) = scaleMatrix 2 (transpose m) := rfl")],
         ["in the application\n  C01Swap.transpose_scale a"]),
    case("C01-ORDER", "the given scale line weakened so that rfl proves the law",
         [("| .scale a e => scaleMatrix a (svalue ρ e)", "| .scale _ e => svalue ρ e"),
          ("transpose_scale a (svalue ρ e)", "rfl")],
         ["Keep the given definition of svalue."]),
    case("C01-HAND", "hw4b without the transpose",
         [("((3, 2), [[-4, 2], [-2, 4], [0, 6]])", "((2, 3), [[-4, -2, 0], [2, 4, 6]])")],
         ["hw4b: τ(2·A)의 모양과 행을 다시 계산한다"], ["[[-4, 2], [-2, 4], [0, 6]]", "(3, 2)"]),
    case("C01-ZERO", "the literal takes the shape of x",
         [("def hw5b : Nat × Nat := (1, 1)", "def hw5b : Nat × Nat := (2, 3)")],
         ["hw5b: 리터럴의 모양을 다시 본다"], ["(1, 1)"]),
    # Chapter 2
    case("C02-PROBE", "only one axis differs from what the name says (names swapped)",
         [("def rowOnly : Matrix := ⟨3, 3, fun _ _ => 0⟩", "def rowOnly : Matrix := ⟨2, 1, fun _ _ => 0⟩"),
          ("def colOnly : Matrix := ⟨2, 1, fun _ _ => 0⟩", "def colOnly : Matrix := ⟨3, 3, fun _ _ => 0⟩")],
         ["rowOnly: it must share only the number of columns with A.",
          "colOnly: it must share only the number of rows with A."], ["needs 3 rows", "needs 2 rows"]),
    case("C02-PROBE", "decided by native_decide (an extra axiom)",
         [(":= rfl\n\ntheorem col_mismatch", ":= by native_decide\n\ntheorem col_mismatch")],
         ["unapproved or missing axiom report for row_mismatch"]),
    case("C02-PROBE", "bypass: no import, own Chapter02.observe", text=BYPASS_PROBE,
         expected=["Chapter01.Matrix", "already been declared"]),
    case("C02-LEFT", "the transpose read as swapping the recorded pair",
         [("def firstError₁ : EvalError := .shapeMismatch (3, 1) (2, 3)",
           "def firstError₁ : EvalError := .shapeMismatch (2, 3) (3, 1)")],
         ["firstError₁: 왼쪽부터 평가한다. 전치가 기록된 두 모양을 바꾸는가?"],
         ["(3, 1) (2, 3)"]),
    case("C02-LEFT", "the error of the right addition reported for lateError's outer sum",
         [("def firstError₂ : EvalError := .shapeMismatch (3, 2) (3, 1)",
           "def firstError₂ : EvalError := .shapeMismatch (2, 3) (3, 1)")],
         ["firstError₂: 왼쪽이 성공하면 오른쪽을 평가한다"],
         ["(3, 2) (3, 1)"]),
    case("C02-NOERR", "the transpose case keeps the child's matrix",
         [("    exact ⟨transpose m, by simp only [seval, hm]; rfl⟩",
           "    exact ⟨m, by simp only [seval, hm]; rfl⟩")],
         ["C02-NOERR FAIL"]),
    case("C03-TRACE", "the observation of the sum, without the transpose",
         [(".ok ((3, 2), [[-4, 2], [-2, 4], [0, 6]])", ".ok ((2, 3), [[-4, -2, 0], [2, 4, 6]])")],
         ["traceOkAnswer: compute the inner sum first, then transpose it"],
         ["[[-4, 2], [-2, 4], [0, 6]]", "(3, 2)"]),
    case("C02-SWAP", "right-first evaluation predicted to swap the pair in the error",
         [("evalRight ρD swapExpr = .error (.shapeMismatch (2, 3) (3, 1)) := rfl",
           "evalRight ρD swapExpr = .error (.shapeMismatch (3, 1) (2, 3)) := rfl")],
         ["Type mismatch\n  order_swap_D"], ["[[-1, 0, 1], [2, 3, 4]]"]),
    case("C02-SWAP", "correct, swapAnswer written as an entry function", passes=True,
         edits=[("def swapAnswer : Matrix := sumMatrix B A rfl rfl",
                 "def swapAnswer : Matrix := ⟨2, 3, fun i j => B.entry i j + A.entry i j⟩")]),
    # rfl closes order_swap_A only when the entries add in the order addMatrices builds (B first).
    case("C02-SWAP", "swapAnswer with A's entry first, closed by rfl",
         [("def swapAnswer : Matrix := sumMatrix B A rfl rfl",
           "def swapAnswer : Matrix := ⟨2, 3, fun i j => A.entry i j + B.entry i j⟩")],
         ["order_swap_A"]),
    case("C02-SWAP", "correct, A's entry first, proved with funext and Int.add_comm", passes=True,
         edits=[("def swapAnswer : Matrix := sumMatrix B A rfl rfl",
                 "def swapAnswer : Matrix := ⟨2, 3, fun i j => A.entry i j + B.entry i j⟩"),
                ("theorem order_swap_A : evalRight ρA swapExpr = .ok swapAnswer := rfl",
                 "theorem order_swap_A : evalRight ρA swapExpr = .ok swapAnswer := by\n"
                 "  change Except.ok (Matrix.mk 2 3 (fun i j => B.entry i j + A.entry i j)) = _\n"
                 "  unfold swapAnswer\n"
                 "  congr 2\n"
                 "  funext i j\n"
                 "  exact Int.add_comm _ _")]),
    case("C03-BRANCH", "a failing child read as a success in the scale case",
         [("      exact .scaleError a ih", "      exact .scaleOk a ih")],
         ["in the application\n  SEvaluates.scaleOk a ih"]),
    case("C03-ZERO", "the derivation given in ρA, where 0·(x+⟨B⟩) succeeds",
         [("theorem zero_error : SEvaluates ρD zeroTimesSum (.error dDB) :=\n"
           "  .scaleError 0 (.addMismatch (.var \"x\") (.lit B) (fun h => by cases h.1))",
           "theorem zero_error : SEvaluates ρA zeroTimesSum (.ok (scaleMatrix 0 S)) :=\n"
           "  .scaleOk 0 (.addOk (.var \"x\") (.lit B) rfl rfl)")],
         ["Type mismatch\n  zero_error"], [".addMismatch"]),
    case("C03-ZERO", "correct, the constant side written as its value", passes=True,
         edits=[("seval ρD zeroTimesSum ≠ seval ρD (.lit Z23)", "seval ρD zeroTimesSum ≠ .ok Z23")]),
    case("C03-RULE", "E+⟨A⟩ derived with R-err, as if the right literal were evaluated",
         [("  .addLeftError (.lit A) example_error", "  .addRightError (.lit A) example_error")],
         ["C03-RULE FAIL"], [".addLeftError"]),
    case("C03-RULE", "correct, the right expression left for Lean to find", passes=True,
         edits=[("  .addLeftError (.lit A) example_error", "  .addLeftError _ example_error")]),
    case("C03-DET", "induction without generalizing the second result",
         [("  induction h₁ generalizing R₂ with", "  induction h₁ with")],
         ["C03-DET FAIL"]),
    case("C02-SCALE", "proved only for literal children, which never fail",
         [("theorem seval_trans_scale (ρ : Env) (a : Int) (e : SExpr) :\n"
           "    seval ρ (.trans (.scale a e)) = seval ρ (.scale a (.trans e)) := by\n"
           "  simp only [seval]\n"
           "  cases seval ρ e with\n"
           "  | ok m => simp only [bind, Except.bind, pure, Except.pure, transpose_scale]\n"
           "  | error d => rfl",
           "theorem seval_trans_scale (ρ : Env) (a : Int) (m : Chapter01.Matrix) :\n"
           "    seval ρ (.trans (.scale a (.lit m))) = seval ρ (.scale a (.trans (.lit m))) :=\n"
           "  congrArg Except.ok (transpose_scale a m)")],
         ["in the application\n  seval_trans_scale ρ a e"]),
    # Chapter 3
    case("C05-APPLY", "only the outer pair erased",
         [('def ex1aAnswer : Expr := .var "x"', 'def ex1aAnswer : Expr := .trans (.trans (.var "x"))')],
         ["ex1aAnswer: opt folds the children first"], ['Expr.var "x" =']),
    case("C04-CONTEXT", "ctxI names the same position as ctxR",
         [("def ctxI : Ctx := .addR (.trans (.trans (.var \"y\"))) (.trans .hole)\ndef dI : Expr := .var \"x\"",
           "def ctxI : Ctx := ctxR\ndef dI : Expr := dR")],
         ["ctxR and ctxI must name two different positions"], ["(.trans .hole)", "Ctx.trans Ctx.hole"]),
    case("C04-PROBE", "y equal to x cannot change the entries",
         [("def sameShapeY : Matrix := B", "def sameShapeY : Matrix := A")],
         ["sameShapeY: both results must succeed"], ["[[1, 1, 1]"]),
    case("C05-SYMMETRY", "sharpM symmetric about the diagonal",
         [("fun i j => Int.ofNat (2 * i.val + j.val)", "fun i j => Int.ofNat (i.val + j.val)")],
         ["observe (inputs sharpM sharpM) (badDrop (Expr.var \"x\")) ≠"], ["2 * i.val"]),
    case("C05-SYMMETRY", "blindM not square",
         [("def blindM : Matrix := ⟨2, 2, fun i j => Int.ofNat (i.val + j.val)⟩",
           "def blindM : Matrix := ⟨1, 2, fun i j => Int.ofNat (i.val + j.val)⟩")],
         ["blindM must be square."]),
    case("C05-SYMMETRY", "xs and ys both square",
         [("def xs : Matrix := B", "def xs : Matrix := ⟨2, 2, fun _ _ => 0⟩"),
          ("def ys : Matrix := D", "def ys : Matrix := ⟨3, 3, fun _ _ => 0⟩")],
         ["observe (inputs xs ys) distLeft ≠ observe (inputs xs ys) distRight\nis false"]),
    case("C05-LITERAL", "T(⟨B⟩) left unchanged, as opt leaves it",
         [("def foldedB : Expr := .lit (transpose B)", "def foldedB : Expr := .trans (.lit B)")],
         ["foldedB: walk first folds the child ⟨B⟩"], ["transpose B", "transpose Chapter04.B"]),
    case("C05-IDEMPOTENT", "the fixed point lemma applied to e instead of opt e",
         [("opt_fixed (opt e) (opt_normal e)", "opt_fixed e (opt_normal e)")],
         ["Application type mismatch"], ["opt_fixed (opt e)"]),
    case("C05-REACH", "the transpose branch stops before cancelPair",
         [("    exact steps_append h₁ h₂", "    exact h₁")],
         ["Steps c.trans (opt c.trans)"], ["cancelPair (opt c)"]),
    case("C05-TERMINATE", "omega before unfolding size",
         [("  | pair d => simp only [size]; omega", "  | pair d => omega")],
         ["omega could not prove the goal"]),
    case("C05-TERMINATE", "the induction hypothesis used as the goal of InT",
         [("  | inT _ ih => simp only [size]; omega", "  | inT _ ih => exact ih")],
         ["Type mismatch"]),
    case("C05-TERMINATE", "correct, the Pair case written with show", passes=True,
         edits=[("  | pair d => simp only [size]; omega",
                 "  | pair d => show size d < size d + 1 + 1; omega")]),
    case("C04-WRAP", "the variable branch with no rule use",
         [("  | var x => exact .step (.pair _) (.refl _)", "  | var x => exact .refl _")],
         ["Steps (wrapVars (Expr.var x)) (Expr.var x)"], [".step (.pair _)"]),
    case("C05-SCALE", "shallow SNoPair that only looks one level below a scale",
         [("def SNoPair : SExpr → Prop\n"
           "  | .lit _ | .var _ => True\n"
           "  | .add l r => SNoPair l ∧ SNoPair r\n"
           "  | .trans (.trans _) => False\n"
           "  | .trans e => SNoPair e\n"
           "  | .scale _ e => SNoPair e\n", SHALLOW_SNOPAIR),
          ("  | scale a c ih => exact ih\n", SHALLOW_SOPT)],
         ["SNoPair: a pair deeper inside the child of a scale is still a pair.",
          "SNoPair: the scale clause must find a pair at any depth of its child"],
         ["SNoPair e"]),
    # Chapter 4
    case("C06-OPERANDS", "add predicted to report the shapes top first",
         [("run ρD foldedCode [] = .error (.eval (.shapeMismatch (3, 1) (2, 3))) := rfl",
           "run ρD foldedCode [] = .error (.eval (.shapeMismatch (2, 3) (3, 1))) := rfl")],
         ["Type mismatch\n  operands_mismatch"], ["[[-1, 0, 1], [2, 3, 4]]"]),
    case("C06-PREPARE", "the stack after preparation written bottom first",
         [("theorem prepare_on_D : run ρA prepare [D] = .ok [B, A, D] := rfl",
           "theorem prepare_on_D : run ρA prepare [D] = .ok [A, B, D] := rfl")],
         ["Type mismatch\n  prepare_on_D"], ["[[-1, 0, 1], [2, 3, 4]]"]),
    case("C06-FAILURE", "the first add predicted to fail in ρA as well",
         [("run ρA (foldedCode ++ [.add]) [] = .error (.stackUnderflow 2) := by\n"
           "  have h : run ρA foldedCode [] = .ok [S] := rfl\n"
           "  rw [run_append, h]\n"
           "  rfl",
           "run ρA (foldedCode ++ [.add]) [] = .error (.stackUnderflow 1) := by\n"
           "  have h : run ρA foldedCode [] = .ok [S] := rfl\n"
           "  rw [run_append, h]\n"
           "  rfl")],
         ["Type mismatch\n  failure_on_A"], ["[[-1, 0, 1], [2, 3, 4]]"]),
    case("C06-SCALE", "scale 0 predicted to make a zero matrix on the empty stack",
         [("theorem scale_zero_empty : stepScale ρA (.scale 0) [] = .error (.stackUnderflow 1) :=\n"
           "  scale_empty ρA 0",
           "theorem scale_zero_empty : stepScale ρA (.scale 0) [] = .ok [scaleMatrix 0 A] := rfl")],
         ["Type mismatch\n  scale_zero_empty"]),
    case("C06-APPEND", "induction without generalizing the stack",
         [("  induction first generalizing stack with", "  induction first with")],
         ["Function expected"], ["generalizing stack"]),
    case("C06-POSITION", "the order of the two instructions predicted not to matter",
         [("runScale ρA [.scale 0, .base (.load \"x\")] [] = .error (.stackUnderflow 1) := rfl",
           "runScale ρA [.scale 0, .base (.load \"x\")] [] = .ok [scaleMatrix 0 A] := rfl")],
         ["Type mismatch\n  position_scale_first"], ["[[0, 0, 0], [0, 0, 0]]"]),
    case("C06-DEPTH", "induction on the sequence without generalizing the stack",
         [("  induction p generalizing s with", "  induction p with")],
         ["Application type mismatch"], ["generalizing s"]),
    case("C06-DEPTH", "omega before unfolding netEffect",
         [("      simp only [netEffect]\n      omega", "      omega")],
         ["omega could not prove the goal"]),
    case("C06-DEPTH", "correct, the two equations rewritten before omega", passes=True,
         edits=[("      simp only [netEffect]\n      omega",
                 "      rw [h2, h1]\n      simp only [netEffect]\n      omega")]),
    # Chapter 5
    case("C07-PREDICT", "the saved A kept below the sum, and S read as enough for add",
         [("def savedA : Observation := .ok [((2, 3), [[-3, -1, 1], [3, 5, 7]])]",
           "def savedA : Observation := .ok [((2, 3), [[-3, -1, 1], [3, 5, 7]]), ((2, 3), [[-2, -1, 0], [1, 2, 3]])]"),
          ("def savedNone : Observation := .error (.stackUnderflow 2)",
           "def savedNone : Observation := .ok [((2, 3), [[-1, 0, 1], [2, 3, 4]])]")],
         ["savedA: the continuation add reads", "savedNone: what does the continuation add find"],
         ["stackUnderflow 2", "saved A as its left", "holds S only"]),
    case("C07-PREDICT", "the shapes of the continuation error reported top first",
         [("def savedD : Observation := .error (.eval (.shapeMismatch (3, 1) (2, 3)))",
           "def savedD : Observation := .error (.eval (.shapeMismatch (2, 3) (3, 1)))")],
         ["savedD: which value does the continuation add read"], ["shapeMismatch (3, 1) (2, 3)"]),
    case("C07-RESUME", "program drops the continuation, statements weakened to match",
         [("  compile (opt e) ++ (.transpose :: k)", "  compile (opt e) ++ [.transpose]"),
          ("    program e k = compile (opt e) ++ ([.transpose] ++ k) := by\n  rfl",
           "    program e k = compile (opt e) ++ [.transpose] := by\n  rfl"),
          ("    run ρ (program e k) s = run ρ k (transpose m :: s) := by",
           "    run ρ (program e k) s = .ok (transpose m :: s) := by")],
         ["Type mismatch\n  program_code e k", "Type mismatch\n  resume ρ e m h s k"], [".transpose :: k"]),
    case("C07-RESUME", "buggyResult predicted as if k ran",
         [("def buggyResult : Observation := .ok [((1, 3), [[2, 1, 0]])]",
           "def buggyResult : Observation := .error (.stackUnderflow 2)")],
         ["buggyResult: run exactly the instruction list that buggy returns."],
         ["[[2, 1, 0]]", "pushes D and transposes"]),
    case("C07-RIGHT", "the saved D forgotten before the right operand",
         [("def beforeRight : Observation :=\n  .ok [((2, 3), [[1, 1, 1], [1, 1, 1]]), ((3, 1), [[2], [1], [0]])]",
           "def beforeRight : Observation :=\n  .ok [((2, 3), [[1, 1, 1], [1, 1, 1]])]")],
         ["beforeRight: run only the code of the left operand on the initial stack."],
         ["((3, 1), [[2], [1], [0]])", "saved D"]),
    case("C07-ORDER", "the two generators' errors swapped",
         [("def leftFirstError : Observation := .error (.eval (.shapeMismatch (3, 1) (2, 3)))",
           "def leftFirstError : Observation := .error (.eval (.shapeMismatch (2, 3) (3, 1)))"),
          ("def rightFirstError : Observation := .error (.eval (.shapeMismatch (2, 3) (3, 1)))",
           "def rightFirstError : Observation := .error (.eval (.shapeMismatch (3, 1) (2, 3)))")],
         ["leftFirstError: draw the stack just before add", "rightFirstError: draw the stack just before add"],
         ["pushes D first", "pushes B first", "reads D as", "reads B as"]),
    case("C07-PLAIN", "the calc step after compile_stack without closing the match",
         [("by rw [compile_stack] <;> rfl", "by rw [compile_stack]")],
         ["unsolved goals"]),
    case("C07-REJECT", "Theorem 7.4 used before the preparation code is cut off",
         [("  rw [run_append, ready]\n  change run ρ (compile (opt e) ++ k) prepared = _\n  rw [optimized_after, h]",
           "  rw [optimized_after, h]")],
         ["Did not find an occurrence of the pattern"], ["run_append, ready"]),
    # The book's solution fills both hypotheses: the extended Theorem 7.4 holds unconditionally.
    case("C07-SCALE", "the solution's closed theorem, pinned without hypotheses", passes=True,
         edits=[("  soptimized_after scale_append_holds sopt_preserves ρ e s k",
                 "  soptimized_after scale_append_holds sopt_preserves ρ e s k\n\n"
                 "example : ∀ (ρ : Env) (e : SExpr) (s : Stack) (k : List ScaleInstr),\n"
                 "    runScale ρ (scompile (sopt e) ++ k) s =\n"
                 "      match seval ρ e with\n"
                 "      | .ok m => runScale ρ k (m :: s)\n"
                 "      | .error d => .error (.eval d) := soptimized_after_closed")]),
    case("C07-SCALE", "scale a placed before the child's code",
         [("  | .scale a e => scompile e ++ [.scale a]", "  | .scale a e => [.scale a] ++ scompile e")],
         ["scompile: scale a needs the value of the child on the stack"]),
    case("C07-LENGTH", "omega before the lengths of the joined lists are unfolded",
         [("    simp only [compile, size, List.length_append, List.length_singleton]\n    omega",
           "    simp only [compile, size]\n    omega")],
         ["omega could not prove the goal"]),
    case("C07-LENGTH", "rightFirst's sum rewritten with the hypotheses but not reordered",
         [("  | add l r ihL ihR =>\n    simp only [rightFirst, size, List.length_append, List.length_singleton]\n    omega",
           "  | add l r ihL ihR =>\n    simp only [rightFirst, size, List.length_append, List.length_singleton]\n    rw [ihL, ihR]")],
         ["unsolved goals"]),
    case("C07-LENGTH", "correct, compile's sum rewritten with the hypotheses instead of omega", passes=True,
         edits=[("  | add l r ihL ihR =>\n    simp only [compile, size, List.length_append, List.length_singleton]\n    omega",
                 "  | add l r ihL ihR =>\n    rw [compile, size, List.length_append, List.length_append, ihL, ihR]\n    rfl")]),
    case("C08-INFER", "the failure under Γ_D missed, as if x still had the shape 2×3",
         [("def nestedOnD : Option Shape := none", "def nestedOnD : Option Shape := some (2, 3)")],
         ["nestedOnD: Γ_D gives x a different shape from Γ_A"], ["nestedOnD : Option Shape := none"]),
    case("C08-INFER", "the transposes of the sum not swapped",
         [("def transSumOnA : Option Shape := some (3, 2)", "def transSumOnA : Option Shape := some (2, 3)")],
         ["transSumOnA: a transpose swaps the two numbers"], ["some (3, 2)"]),
    case("C08-RULES", "the premises of the inner Add written in the wrong order",
         [('  .add (.lit B) (.add (.var "x") (.lit B))', '  .add (.lit B) (.add (.lit B) (.var "x"))')],
         ["Application type mismatch"]),
    case("C08-RULES", "inversion stopped before the premise about the literal",
         [("      cases hx\n      cases hb", "      cases hx")],
         ["unsolved goals"]),
    case("C08-UNIQUE", "rule induction without generalizing the second shape",
         [("  induction h₁ generalizing s₂ with", "  induction h₁ with")],
         ["Application type mismatch"]),
    case("C08-SAFE", "the sum built in evaluation order, b before a",
         [("    refine ⟨sumMatrix a b hr hc, ?_, hsa⟩\n    simp only [evalRight, ha, hb]\n"
           "    exact addMatrices_ok a b hr hc",
           "    refine ⟨sumMatrix b a hr.symm hc.symm, ?_, hsb⟩\n    simp only [evalRight, ha, hb]\n"
           "    exact addMatrices_ok b a hr.symm hc.symm")],
         ["Type mismatch"]),
    case("C08-ERROR", "the right child's error reported first",
         [("    | .error d, _ => .error d\n    | .ok _, .error d => .error d",
           "    | _, .error d => .error d\n    | .error d, .ok _ => .error d")],
         ["check: when both children of an addition fail, report the error that eval reports first."],
         ),
    case("C08-ERROR", "the mismatch pair reported in the wrong order",
         [("    | .ok p, .ok q => if p = q then .ok p else .error (.shapeMismatch p q)",
           "    | .ok p, .ok q => if p = q then .ok p else .error (.shapeMismatch q p)")],
         ["check: on bigE under Γ_D the addition must report the pair that eval reports on ρ_D."],
         ),
    case("C08-SCALE", "scaling treated like a transpose",
         [("  | .scale _ e => sshapeOf Γ e", "  | .scale _ e => (sshapeOf Γ e).map Prod.swap")],
         ["sshapeOf: scaleMatrix keeps the rows and the columns of its matrix."]),
    case("C08-SCALE", "the factor 0 read as a reason for the check to pass",
         [("def zeroScaledOnD : Option Shape := none", "def zeroScaledOnD : Option Shape := some (3, 1)")],
         ["zeroScaledOnD: the factor 0 does not change the shapes that the addition compares."],
         ["zeroScaledOnD : Option Shape := none"]),
    # Chapter 9
    case("C09-TRACE", "the load step is skipped",
         [('exact .step (.load "x" [.push Chapter04.B, .add] [])\n'
           '    (.step (.push Chapter04.B [.add] [Chapter04.A])\n'
           '      (.step (.addOk rfl) (.refl (.run [] [S]))))',
           'exact .step (.push Chapter04.B [.add] [Chapter04.A])\n'
           '    (.step (.addOk rfl) (.refl (.run [] [S])))')],
         ["Application type mismatch"]),
    case("C09-STUCK", "only a successful instruction supplies a next state",
         [('      | error err => exact ⟨.fail err, Chapter09.mstep_iff_step.mpr (by rw [hs])⟩',
           '      | error err => exact ⟨.run rest s, Chapter09.mstep_iff_step.mpr (by rw [hs])⟩')],
         ["unsolved goals"]),
    case("C09-DET", "underflow is treated as a possible successful addition",
         [("    simp only [List.length_cons] at short\n    omega", "    rfl")],
         ["Tactic `rfl` failed"]),
    case("C09-RUN", "the remaining code is run on the original stack",
         [("(ih next h)", "(ih s h)")],
         ["Application type mismatch"]),
    case("C09-SCALE", "the scale rule consumes two operands",
         [('(.fail (.stackUnderflow 1))\n\ntheorem scaleStepIff', '(.fail (.stackUnderflow 2))\n\ntheorem scaleStepIff')],
         ["Tactic `rfl` failed"]),
    # Chapter 10
    case("C10-DIAGRAM", "the continuation transpose is consumed instead of kept pending",
         [("def diagramStateA : State := .run [.transpose] [S, D]",
           "def diagramStateA : State := .run [] [S, D]")],
         ["Not a definitional equality"]),
    case("C10-LIT", "the child is run with continuation k instead of .transpose :: k",
         [("obtain ⟨σ, hσ, hm⟩ := ih (.transpose :: k) s",
           "obtain ⟨σ, hσ, hm⟩ := ih k s")],
         ["Application type mismatch"]),
    case("C10-BACK", "wrongLoad pushes A instead of D so the witness no longer reaches [D]",
         [("NdStep ρ (.run (.load x :: c) s) (.run c (D :: s))",
           "NdStep ρ (.run (.load x :: c) s) (.run c (Chapter04.A :: s))")],
         ["Type mismatch"]),
    case("C10-PIPE", "the final-state uniqueness proof drops List.append_nil",
         [("  rw [List.append_nil] at hsteps\n  have heq := MStar.final_unique hrun hsteps hf trivial",
           "  have heq := MStar.final_unique hrun hsteps hf trivial")],
         ["Application type mismatch"]),
    case("C10-SCALE", "scaleOk applies the transpose step instead of the scale step",
         [("(.step (.scale a k m s) (.refl (.run k (scaleMatrix a m :: s))))",
           "(.step (.baseOk (.trans [] m s)) (.refl (.run k (scaleMatrix a m :: s))))")],
         ["Application type mismatch"]),
]


def submissions():
    book = {}
    for chapter in CHAPTERS:
        for exercise, code in solutions(chapter_path(chapter).read_text()).items():
            header = starter_header(ROOT / "pilot/exercises" / f"{chapter:02}" / f"{exercise}.lean")
            book[exercise] = (header + "\n\n" if header else "") + code
    for item in CASES:
        text = item["text"]
        if text is None:
            text = book[item["exercise"]]
            for old, new in item["edits"]:
                if old not in text:
                    raise RuntimeError(f"{item['exercise']} ({item['label']}): "
                                       f"the book solution no longer contains {old!r}")
                text = text.replace(old, new, 1)
        yield item, text


def check_wrong_answers(copy):
    """Run every case in the copy of pilot/ and return the number of cases."""
    problems = []
    covered = set()
    for number, (item, text) in enumerate(submissions()):
        exercise = item["exercise"]
        draft = copy / f"MyWrong{number}.lean"
        draft.write_text(text)
        run = subprocess.run([sys.executable, "check_exercise.py", exercise, draft.name], cwd=copy,
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        draft.unlink()
        output = run.stdout
        verdict = f"{exercise} PASS" if item["passes"] else f"{exercise} FAIL"
        wrong = []
        if (run.returncode == 0) != item["passes"] or verdict not in output:
            wrong.append(f"expected {verdict}")
        wrong += [f"missing message {m!r}" for m in item["expected"] if m not in output]
        wrong += [f"answer shown: {h!r}" for h in item["hidden"] if h in output]
        if SORRY in output:
            wrong.append("the submission relies on sorry")
        if wrong:
            problems.append(f"{exercise} ({item['label']}): {'; '.join(wrong)}\n{output}")
        else:
            print(f"{exercise}: {item['label']}: {'PASS' if item['passes'] else 'FAIL'} as expected")
        if not item["passes"] and item["text"] is None:
            covered.add(exercise)
    starters = {p.stem for p in (copy / "exercises").glob("*/*.lean")}
    if starters - covered:
        problems.append(f"exercises without a wrong-answer case: {sorted(starters - covered)}")
    if problems:
        raise RuntimeError("\n\n".join(problems))
    return len(CASES)


if __name__ == "__main__":
    from tempfile import TemporaryDirectory
    from workspace import copy_workspace
    with TemporaryDirectory() as directory:
        copy = copy_workspace(Path(directory))
        for chapter in CHAPTERS:
            subprocess.run(["lake", "build", f"Chapter{chapter:02}"], cwd=copy, check=True)
        print(f"{check_wrong_answers(copy)} wrong and alternative answers got the expected verdicts.")
