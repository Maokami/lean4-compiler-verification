import Chapter01

open Chapter01

-- 종이에서 2·A와 τ(2·A)를 먼저 계산한다 · Compute 2·A and τ(2·A) on paper first
def hw4a : (Nat × Nat) × List (List Int) := sorry
def hw4b : (Nat × Nat) × List (List Int) := sorry

theorem two_times_A : view (scaleMatrix 2 A) = hw4a := by
  sorry

theorem transpose_two_times_A : view (transpose (scaleMatrix 2 A)) = hw4b := by
  sorry
