import Chapter00

open Chapter00

-- 종이에서 세 값을 먼저 계산한다 · Compute the three values on paper first
def eval₁ : Shape := sorry

def eval₂ : Nat := sorry

def eval₃ : List Nat := sorry

theorem eval₁_check : swapShape (entries (2, 3), 4) = eval₁ := by
  sorry

theorem eval₂_check : totalEntries [(2, 3), swapShape (2, 3), (1, 1)] = eval₂ := by
  sorry

theorem eval₃_check : entryCounts [(3, 1), (0, 5)] = eval₃ := by
  sorry
