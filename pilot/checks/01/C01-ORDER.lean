import Chapter01
open Chapter01
open C01Order

example (ρ : Env) (m : Matrix) (x : String) (a : Int) (e : SExpr) :
    svalue ρ (.lit m) = m ∧ svalue ρ (.var x) = ρ x ∧
      svalue ρ (.trans e) = transpose (svalue ρ e) ∧
      svalue ρ (.scale a e) = scaleMatrix a (svalue ρ e) := by
  first
  | exact ⟨rfl, rfl, rfl, rfl⟩
  | fail "svalue: 주어진 정의를 그대로 둔다 · Keep the given definition of svalue."
theorem checked_value_trans_scale (ρ : Env) (a : Int) (e : SExpr) :
    svalue ρ (.trans (.scale a e)) = svalue ρ (.scale a (.trans e)) := value_trans_scale ρ a e
#print axioms checked_value_trans_scale
