import Chapter02

open Chapter01 (Matrix)
open Chapter02

-- 열 수만 A와 같다 · Same column count as A only
def rowOnly : Matrix := sorry
-- 행 수만 A와 같다 · Same row count as A only
def colOnly : Matrix := sorry

theorem row_mismatch :
    observe ρA (.add (.lit A) (.lit rowOnly)) =
      .error (.shapeMismatch (2, 3) (3, 3)) := sorry

theorem col_mismatch :
    observe ρA (.add (.lit A) (.lit colOnly)) =
      .error (.shapeMismatch (2, 3) (2, 1)) := sorry
