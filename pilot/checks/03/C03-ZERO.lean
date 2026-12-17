import Chapter03
namespace CheckC03Zero

open Chapter01 (Matrix view scaleMatrix)
open Chapter02
open Chapter03

example : zeroTimesSum = .scale 0 (.add (.var "x") (.lit B)) := by
  first
  | rfl
  | fail "zeroTimesSum: keep the given expression 0·(x+⟨B⟩)."

example : view Z23 = ((2, 3), [[0, 0, 0], [0, 0, 0]]) := by
  first
  | decide
  | fail "Z23: keep the given 2×3 zero matrix."

example : seval ρA (.scale 0 (.add (.var "x") (.lit B))) = .ok (scaleMatrix 0 S) := zero_ok

example : view (scaleMatrix 0 S) = view Z23 := zero_entries

example : SEvaluates ρD (.scale 0 (.add (.var "x") (.lit B))) (.error dDB) := zero_error

example : seval ρD (.scale 0 (.add (.var "x") (.lit B))) ≠ seval ρD (.lit Z23) :=
  zero_const_differs

end CheckC03Zero

#print axioms zero_ok
#print axioms zero_entries
#print axioms zero_error
#print axioms zero_const_differs
