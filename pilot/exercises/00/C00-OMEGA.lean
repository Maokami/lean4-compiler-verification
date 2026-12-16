import Chapter00

open Chapter00

theorem omega₁ (n : Nat) : entries (n, 2) = n + n := by
  sorry

theorem omega₂ (s : Shape) (h : s.1 + 2 ≤ s.2) : s.1 < s.2 := by
  sorry

theorem omega₃ (n : Nat) : totalEntries [(1, n), (n, 1)] = 2 * n := by
  sorry
