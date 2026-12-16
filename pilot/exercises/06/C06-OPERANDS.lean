import Chapter04

open Chapter03 (A B D ρA ρD)
open Chapter04

-- (1a) [load x, add], x = A
theorem operands_short : run ρA shortCode [] = .error (.stackUnderflow 2) := by
  sorry

-- (1b) foldedCode, x = D
theorem operands_mismatch :
    run ρD foldedCode [] = .error (.eval (.shapeMismatch (3, 1) (2, 3))) := by
  sorry

-- (1c) foldedCode, x = A
theorem operands_sum : run ρA foldedCode [] = .ok [S] := by
  sorry
