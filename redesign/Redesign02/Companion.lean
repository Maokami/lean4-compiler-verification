import Redesign02.Core

namespace Redesign02

open Chapter02 (Env Expr eval)

-- book:Evaluates_toEval
theorem Evaluates.toEval {ρ : Env} {e : Expr} {R : Result} (h : Evaluates ρ e R) :
    eval ρ e = R := by
  induction h with
  | lit m => exact eval_lit ρ m
  | var x => exact eval_var ρ x
  | transOk _ ih =>
    rw [eval_trans, ih]
    rfl
  | transError _ ih =>
    rw [eval_trans, ih]
    rfl
  | addLeftError _ _ ih =>
    rw [eval_add, ih]
    rfl
  | addRightError _ _ ihL ihR =>
    rw [eval_add, ihL]
    simp only [Except.bind, ihR]
  | addOk _ _ hr hc ihL ihR =>
    rw [eval_add, ihL]
    simp only [Except.bind, ihR]
    exact addMatrices_ok _ _ hr hc
  | addMismatch _ _ hne ihL ihR =>
    rw [eval_add, ihL]
    simp only [Except.bind, ihR]
    exact addMatrices_mismatch _ _ hne
-- book:end

-- book:eval_has_derivation
theorem eval_has_derivation (ρ : Env) (e : Expr) : Evaluates ρ e (eval ρ e) := by
  induction e with
  | lit m => exact .lit m
  | var x => exact .var x
  | trans e ih =>
    rw [eval_trans]
    cases h : eval ρ e with
    | ok m =>
      rw [h] at ih
      exact .transOk ih
    | error d =>
      rw [h] at ih
      exact .transError ih
  | add l r ihL ihR =>
    rw [eval_add]
    cases hl : eval ρ l with
    | error d =>
      rw [hl] at ihL
      exact .addLeftError r ihL
    | ok a =>
      rw [hl] at ihL
      simp only [Except.bind]
      cases hr : eval ρ r with
      | error d =>
        rw [hr] at ihR
        exact .addRightError ihL ihR
      | ok b =>
        rw [hr] at ihR
        simp only []
        by_cases h : a.rows = b.rows ∧ a.cols = b.cols
        · rw [addMatrices_ok a b h.1 h.2]
          exact .addOk ihL ihR h.1 h.2
        · rw [addMatrices_mismatch a b h]
          exact .addMismatch ihL ihR h
-- book:end

-- book:eval_iff
theorem evaluates_iff {ρ : Env} {e : Expr} {R : Result} :
    Evaluates ρ e R ↔ eval ρ e = R := by
  exact ⟨Evaluates.toEval, fun h => h ▸ eval_has_derivation ρ e⟩
-- book:end

-- book:corollaries
theorem evaluates_deterministic {ρ : Env} {e : Expr} {R₁ R₂ : Result}
    (h₁ : Evaluates ρ e R₁) (h₂ : Evaluates ρ e R₂) : R₁ = R₂ :=
  h₁.toEval.symm.trans h₂.toEval

theorem evaluates_total (ρ : Env) (e : Expr) : ∃ R, Evaluates ρ e R :=
  ⟨eval ρ e, eval_has_derivation ρ e⟩
-- book:end

-- book:trans_error_inv
theorem trans_error_inv {ρ : Env} {e : Expr} {d : Chapter02.EvalError}
    (h : Evaluates ρ (.trans e) (.error d)) : Evaluates ρ e (.error d) := by
  cases h with
  | transError hChild => exact hChild
-- book:end

end Redesign02
