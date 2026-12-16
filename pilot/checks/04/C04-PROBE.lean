import Chapter03
namespace CheckC03Probe

open Chapter01 (Matrix)
open Chapter02 (Expr Observation inputs observe)

private def run (y : Matrix) : Observation × Observation :=
  (observe (inputs Chapter03.A y) (.add (.var "x") (.var "y")),
   observe (inputs Chapter03.A y) (.add (.var "x") (.var "x")))

private def differ : Observation × Observation → Bool
  | (.ok (a, es), .ok (b, fs)) => a == b && es != fs
  | _ => false

private def vanish : Observation × Observation → Bool
  | (.error _, .ok _) => true
  | _ => false

example : trial = run := rfl

example : differ (run sameShapeY) = true := by
  first
  | decide
  | fail "sameShapeY: both results must succeed, same shape, different entries."

example : vanish (run badShapeY) = true := by
  first
  | decide
  | fail "badShapeY: x + y must fail and the duplicate x + x must succeed."

example : valuesDiffer (trial sameShapeY) = true := ex3a
example : errorDisappears (trial badShapeY) = true := ex3b

end CheckC03Probe

#print axioms sameShapeY
#print axioms badShapeY
#print axioms ex3a
#print axioms ex3b
