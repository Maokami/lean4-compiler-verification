import Chapter08

open Chapter01 (shape)
open Chapter02 (Expr Env EvalError eval eval_trans eval_add competing)
open Chapter02 (addMatrices addMatrices_ok addMatrices_mismatch)
open Chapter04 (bigE)
open Chapter08 (Shape ShapeEnv ΓA ΓD Fits)

-- 첫 오류를 보고하는 검사 · a check that reports the first error
def check (Γ : ShapeEnv) : Expr → Except EvalError Shape
  | .lit m => .ok (shape m)
  | .var x => .ok (Γ x)
  | .trans e =>
    match check Γ e with
    | .ok s => .ok s.swap
    | .error d => .error d
  | .add l r => sorry

theorem check_eval {Γ : ShapeEnv} {ρ : Env} (hfit : Fits Γ ρ) (e : Expr) :
    check Γ e =
      match eval ρ e with
      | .ok m => .ok (shape m)
      | .error d => .error d := sorry
