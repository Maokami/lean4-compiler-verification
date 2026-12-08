import Chapter01
open Chapter01
open C01Scale

example (ρ : Env) (m : Matrix) : svalue ρ (.lit m) = m := rfl
example (ρ : Env) (x : String) : svalue ρ (.var x) = ρ x := rfl
example (ρ : Env) (e : SExpr) : svalue ρ (.trans e) = transpose (svalue ρ e) := rfl
-- A failure prints this name, not the expected line.
private def multipliedChild (ρ : Env) (a : Int) (e : SExpr) : Matrix := scaleMatrix a (svalue ρ e)
theorem checked_svalue_scale (ρ : Env) (a : Int) (e : SExpr) :
    svalue ρ (.scale a e) = multipliedChild ρ a e := by
  first
  | rfl
  | fail "svalue: .scale 줄의 값이 자식 e의 값에 a를 곱한 행렬이 아니다 · The .scale line does not give the value of the child e multiplied by a."
#print axioms checked_svalue_scale
