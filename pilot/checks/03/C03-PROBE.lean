namespace CheckProbe

open Chapter02 (Observation)
open Chapter03 (compareCandidates)

private def valuesDiffer : Observation × Observation → Bool
  | (.ok (a, entriesA), .ok (b, entriesB)) => decide (a = b ∧ entriesA ≠ entriesB)
  | _ => false

private def errorDisappears : Observation × Observation → Bool
  | (.error _, .ok _) => true
  | _ => false

private def expectedSame := compareCandidates sameShapeY
private def expectedBad := compareCandidates badShapeY

example : valuesDiffer expectedSame = true := by
  first
  | decide
  | fail "sameShapeY: both candidates must succeed with the same shape and different entries."

example : errorDisappears expectedBad = true := by
  first
  | decide
  | fail "badShapeY: the correct candidate must fail and the duplicate must succeed."

example : sameShapePrediction = expectedSame := by
  first
  | decide
  | fail "sameShapePrediction: check both results in the stated order."

example : badShapePrediction = expectedBad := by
  first
  | decide
  | fail "badShapePrediction: check the failure and the successful duplicate."

end CheckProbe

#print axioms sameShapeY
#print axioms badShapeY
#print axioms sameShapePrediction
#print axioms badShapePrediction
