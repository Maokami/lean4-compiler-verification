import Chapter03

open Chapter01 (Matrix view scaleMatrix)
open Chapter02
open Chapter03

def zeroTimesSum : SExpr := .scale 0 (.add (.var "x") (.lit B))
def Z23 : Matrix := ⟨2, 3, fun _ _ => 0⟩

theorem zero_ok : seval ρA zeroTimesSum = .ok (scaleMatrix 0 S) := sorry

theorem zero_entries : view (scaleMatrix 0 S) = view Z23 := sorry

theorem zero_error : SEvaluates ρD zeroTimesSum (.error dDB) := sorry

theorem zero_const_differs : seval ρD zeroTimesSum ≠ seval ρD (.lit Z23) := sorry
