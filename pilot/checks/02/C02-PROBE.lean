namespace CheckProbe

open Chapter01 (sample)
open Chapter02

private def tree : Expr := .add (.var "x") (.var "y")
private def expectedRows := observe (inputs rowMismatch sample) tree
private def expectedCols := observe (inputs colMismatch sample) tree

example : rowMismatch.rows ≠ sample.rows ∧ rowMismatch.cols = sample.cols := by
  first
  | decide
  | fail "rowMismatch: change only the row count of the left input."

example : colMismatch.rows = sample.rows ∧ colMismatch.cols ≠ sample.cols := by
  first
  | decide
  | fail "colMismatch: change only the column count of the left input."

example : rowPrediction = expectedRows := by
  first
  | decide
  | fail "rowPrediction: check the outcome and the operand shapes."

example : colPrediction = expectedCols := by
  first
  | decide
  | fail "colPrediction: check the outcome and the operand shapes."

end CheckProbe

#print axioms rowMismatch
#print axioms colMismatch
#print axioms rowPrediction
#print axioms colPrediction
