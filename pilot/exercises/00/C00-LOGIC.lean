import Chapter00

open Chapter00

theorem logic₁ : entries (2, 3) = 6 ∧ swapShape (2, 3) = (3, 2) := by
  sorry

theorem logic₂ : ∃ s : Shape, entries s = 9 ∧ IsSquare s := by
  sorry

theorem logic₃ {s : Shape} (h : ∃ t : Shape, s = swapShape t ∧ IsSquare t) :
    IsSquare s := by
  sorry
