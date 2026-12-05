example : closedResult = Chapter01.view (Chapter01.transpose Chapter01.column) := by
  first
  | decide
  | fail "The prediction in closedResult is incorrect."
example : Chapter01.view (Chapter01.transpose Chapter01.column) = closedResult :=
  closedPrediction
#print axioms closedResult
#print axioms closedPrediction
