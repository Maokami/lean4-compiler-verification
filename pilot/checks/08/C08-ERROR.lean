import Chapter08
open Chapter01 (shape)
open Chapter02 (Expr Env EvalError eval competing)
open Chapter04 (bigE)
open Chapter08 (Shape ShapeEnv ΓA ΓD Fits)

example : check ΓD bigE = .error (.shapeMismatch (3, 1) (2, 3)) := by
  first
  | rfl
  | fail "check: on bigE under Γ_D the addition must report the pair that eval reports on ρ_D."

example : check ΓA competing = .error (.shapeMismatch (2, 3) (3, 1)) := by
  first
  | rfl
  | fail "check: when both children of an addition fail, report the error that eval reports first."

example {Γ : ShapeEnv} {ρ : Env} (hfit : Fits Γ ρ) (e : Expr) :
    check Γ e =
      match eval ρ e with
      | .ok m => .ok (shape m)
      | .error d => .error d :=
  check_eval hfit e

#print axioms check
#print axioms check_eval
