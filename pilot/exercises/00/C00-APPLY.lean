import Chapter00

open Chapter00

theorem apply₁ : ∀ s : Shape, IsSquare s → IsSquare (swapShape s) := by
  sorry

theorem apply₂ {s : Shape} (h₁ : 0 < s.1) (h₂ : 0 < s.2) :
    0 < totalEntries [s, swapShape s] := by
  sorry
