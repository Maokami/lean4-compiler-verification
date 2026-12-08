import Chapter01

open Chapter01

-- (2a) 들키지 않는 입력, P는 쓰지 않는다 · An input that does not expose the fake (not P)
def m₁ : Matrix := sorry
-- (2b) 모양으로 들키는 입력 · An input that exposes it by shape
def m₂ : Matrix := sorry
-- (2c) 모양은 같고 원소로 들키는 입력 · Same shape, exposed by an entry
def m₃ : Matrix := sorry

-- (once m, twice m)을 종이에서 먼저 계산한다 · Predict (once m, twice m) on paper first
def p₁ : ((Nat × Nat) × List (List Int)) × ((Nat × Nat) × List (List Int)) :=
  sorry
def p₂ : ((Nat × Nat) × List (List Int)) × ((Nat × Nat) × List (List Int)) :=
  sorry
def p₃ : ((Nat × Nat) × List (List Int)) × ((Nat × Nat) × List (List Int)) :=
  sorry

theorem probe₁ : (once m₁, twice m₁) = p₁ := by
  sorry

theorem probe₂ : (once m₂, twice m₂) = p₂ := by
  sorry

theorem probe₃ : (once m₃, twice m₃) = p₃ := by
  sorry
