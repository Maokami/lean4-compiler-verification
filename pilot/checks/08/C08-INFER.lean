import Chapter08
open Chapter04 (B)
open Chapter07 (nested)
open Chapter08 (Shape shapeOf ΓA ΓD)

example : nestedOnA = shapeOf ΓA nested := by
  first
  | rfl
  | fail "nestedOnA: infer the two leaves of the inner addition first, then the outer addition."

example : nestedOnD = shapeOf ΓD nested := by
  first
  | rfl
  | fail "nestedOnD: Γ_D gives x a different shape from Γ_A; compare the two operands of each addition."

example : transSumOnA = shapeOf ΓA (.add (.trans (.var "x")) (.trans (.lit B))) := by
  first
  | rfl
  | fail "transSumOnA: a transpose swaps the two numbers of its child's shape."

#print axioms nestedOnA
#print axioms nestedOnD
#print axioms transSumOnA
