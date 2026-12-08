import Chapter01
open Chapter01

example : hw4a = view (scaleMatrix 2 A) := by
  first
  | decide
  | fail "hw4a: 2·A의 모양과 행을 다시 계산한다 · Recompute the shape and rows of 2·A."
example : hw4b = view (transpose (scaleMatrix 2 A)) := by
  first
  | decide
  | fail "hw4b: τ(2·A)의 모양과 행을 다시 계산한다 · Recompute the shape and rows of τ(2·A)."
example : view (scaleMatrix 2 A) = hw4a := two_times_A
example : view (transpose (scaleMatrix 2 A)) = hw4b := transpose_two_times_A
#print axioms hw4a
#print axioms hw4b
#print axioms two_times_A
#print axioms transpose_two_times_A
