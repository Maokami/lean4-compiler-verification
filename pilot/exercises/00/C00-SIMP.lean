import Chapter00

open Chapter00

-- simp only 목록에 넣을 등식을 고른다 · Choose the equations for the simp only list
theorem simp₁ (l : List Shape) :
    totalEntries (l ++ [(2, 3)]) = totalEntries l + entries (2, 3) := by
  sorry

theorem simp₂ (s : Shape) :
    totalEntries [s, swapShape s] = entries s + entries s := by
  sorry
