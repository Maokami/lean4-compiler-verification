import Chapter02
namespace CheckC02Probe

open Chapter02

example : rowOnly.cols = A.cols ∧ rowOnly.rows ≠ A.rows := by
  first
  | decide
  | fail "rowOnly: it must share only the number of columns with A."

example : colOnly.rows = A.rows ∧ colOnly.cols ≠ A.cols := by
  first
  | decide
  | fail "colOnly: it must share only the number of rows with A."

example : observe ρA (.add (.lit A) (.lit rowOnly)) =
    .error (.shapeMismatch (2, 3) (3, 3)) := row_mismatch

example : observe ρA (.add (.lit A) (.lit colOnly)) =
    .error (.shapeMismatch (2, 3) (2, 1)) := col_mismatch

end CheckC02Probe

#print axioms rowOnly
#print axioms colOnly
#print axioms row_mismatch
#print axioms col_mismatch
