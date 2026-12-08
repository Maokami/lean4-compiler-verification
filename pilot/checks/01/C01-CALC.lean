import Chapter01
open Chapter01

example : ex1 = view (transpose D) := by
  first
  | decide
  | fail "ex1: τ(D)의 모양과 행을 다시 계산한다 · Recompute the shape and rows of τ(D)."
example : view (transpose D) = ex1 := ex1_check
#print axioms ex1
#print axioms ex1_check
