import Chapter00

open Chapter00

-- 등식 (a)–(d)가 rfl만으로 닫히면 true, 아니면 false · true when rfl alone closes equation (a)–(d), false otherwise
def closesByRfl : List Bool := sorry

theorem rfl_a : swapShape (swapShape (2, 3)) = (2, 3) := by
  sorry

theorem rfl_b (l : List Shape) : totalEntries ([] ++ l) = totalEntries l := by
  sorry

theorem rfl_c (l : List Shape) : totalEntries (l ++ []) = totalEntries l := by
  sorry

theorem rfl_d (s : Shape) : entries (swapShape s) = entries s := by
  sorry
