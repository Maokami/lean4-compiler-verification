import Chapter01
open Chapter01
open C01Zero

example (ρ : Env) (m : Matrix) (x : String) (a : Int) (e : SExpr) :
    svalue ρ (.lit m) = m ∧ svalue ρ (.var x) = ρ x ∧
      svalue ρ (.trans e) = transpose (svalue ρ e) ∧
      svalue ρ (.scale a e) = scaleMatrix a (svalue ρ e) := by
  first
  | exact ⟨rfl, rfl, rfl, rfl⟩
  | fail "svalue: 주어진 정의를 그대로 둔다 · Keep the given definition of svalue."
example : zeroLit = .lit ⟨1, 1, fun _ _ => 0⟩ := rfl
example : hw5a = shape (svalue ρA (.scale 0 (.var "x"))) := by
  first
  | decide
  | fail "hw5a: ρA에서 x의 모양을 다시 본다 · Look again at the shape of x under ρA."
example : hw5b = shape (svalue ρA zeroLit) := by
  first
  | decide
  | fail "hw5b: 리터럴의 모양을 다시 본다 · Look again at the shape of the literal."
theorem checked_zero_shape : shape (svalue ρA (.scale 0 (.var "x"))) = hw5a := zero_shape
theorem checked_lit_shape : shape (svalue ρA zeroLit) = hw5b := lit_shape
#print axioms checked_zero_shape
#print axioms checked_lit_shape
