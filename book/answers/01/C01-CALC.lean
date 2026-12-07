import Chapter01.Core

open Chapter01

def closedResult : (Nat × Nat) × List (List Int) := ((1, 3), [[2, 1, 0]])

theorem closedPrediction : view (transpose column) = closedResult := by
  rfl
