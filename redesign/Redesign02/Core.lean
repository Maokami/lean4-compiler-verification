import Chapter02.Core

namespace Redesign02

open Chapter01 (Matrix shape transpose)
open Chapter02 (Env Expr EvalError addMatrices eval)

-- book:Result
abbrev Result := Except EvalError Matrix
-- book:end

-- book:sumMatrix
def sumMatrix (a b : Matrix) (hr : a.rows = b.rows) (hc : a.cols = b.cols) : Matrix :=
  ⟨a.rows, a.cols, fun i j => a.entry i j + b.entry (Fin.cast hr i) (Fin.cast hc j)⟩
-- book:end

-- book:Evaluates
inductive Evaluates (ρ : Env) : Expr → Result → Prop where
  | lit (m : Matrix) : Evaluates ρ (.lit m) (.ok m)
  | var (x : String) : Evaluates ρ (.var x) (.ok (ρ x))
  | transOk {e : Expr} {m : Matrix} :
      Evaluates ρ e (.ok m) → Evaluates ρ (.trans e) (.ok (transpose m))
  | transError {e : Expr} {d : EvalError} :
      Evaluates ρ e (.error d) → Evaluates ρ (.trans e) (.error d)
  | addLeftError {l : Expr} (r : Expr) {d : EvalError} :
      Evaluates ρ l (.error d) → Evaluates ρ (.add l r) (.error d)
  | addRightError {l r : Expr} {a : Matrix} {d : EvalError} :
      Evaluates ρ l (.ok a) → Evaluates ρ r (.error d) → Evaluates ρ (.add l r) (.error d)
  | addOk {l r : Expr} {a b : Matrix} :
      Evaluates ρ l (.ok a) → Evaluates ρ r (.ok b) →
      (hr : a.rows = b.rows) → (hc : a.cols = b.cols) →
      Evaluates ρ (.add l r) (.ok (sumMatrix a b hr hc))
  | addMismatch {l r : Expr} {a b : Matrix} :
      Evaluates ρ l (.ok a) → Evaluates ρ r (.ok b) →
      ¬ (a.rows = b.rows ∧ a.cols = b.cols) →
      Evaluates ρ (.add l r) (.error (.shapeMismatch (shape a) (shape b)))
-- book:end

-- book:eval_eqs
theorem eval_lit (ρ : Env) (m : Matrix) : eval ρ (.lit m) = .ok m := rfl

theorem eval_var (ρ : Env) (x : String) : eval ρ (.var x) = .ok (ρ x) := rfl

theorem eval_trans (ρ : Env) (e : Expr) :
    eval ρ (.trans e) = (eval ρ e).bind (fun m => .ok (transpose m)) := rfl

theorem eval_add (ρ : Env) (l r : Expr) :
    eval ρ (.add l r) =
      (eval ρ l).bind fun a => (eval ρ r).bind fun b => addMatrices a b := rfl
-- book:end

-- book:addMatrices_ok
theorem addMatrices_ok (a b : Matrix) (hr : a.rows = b.rows) (hc : a.cols = b.cols) :
    addMatrices a b = .ok (sumMatrix a b hr hc) := by
  simp only [addMatrices, dite_eq_left hr, dite_eq_left hc, sumMatrix]
-- book:end

theorem addMatrices_mismatch (a b : Matrix) (h : ¬ (a.rows = b.rows ∧ a.cols = b.cols)) :
    addMatrices a b = .error (.shapeMismatch (shape a) (shape b)) := by
  by_cases hr : a.rows = b.rows
  · have hc : a.cols ≠ b.cols := fun hc => h ⟨hr, hc⟩
    simp only [addMatrices, dite_eq_left hr, dite_eq_right hc]
  · simp only [addMatrices, dite_eq_right hr]

end Redesign02
