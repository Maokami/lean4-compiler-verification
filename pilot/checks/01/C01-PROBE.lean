import Chapter01
open Chapter01

example : once m₁ = twice m₁ ∧ view m₁ ≠ view P := by
  first
  | decide
  | fail "m₁: once와 twice가 같고 P와 다른 입력이어야 한다 · once and twice must agree on m₁, and m₁ must not be P."
example : (once m₂).1 ≠ (twice m₂).1 := by
  first
  | decide
  | fail "m₂: once와 twice의 모양이 달라야 한다 · once and twice must differ in shape on m₂."
example : (once m₃).1 = (twice m₃).1 ∧ (once m₃).2 ≠ (twice m₃).2 := by
  first
  | decide
  | fail "m₃: 모양은 같고 행이 달라야 한다 · once and twice must have the same shape and different rows on m₃."
example : p₁ = (once m₁, twice m₁) := by
  first
  | decide
  | fail "p₁: 두 값을 다시 계산한다 · Recompute both values for m₁."
example : p₂ = (once m₂, twice m₂) := by
  first
  | decide
  | fail "p₂: 두 값을 다시 계산한다 · Recompute both values for m₂."
example : p₃ = (once m₃, twice m₃) := by
  first
  | decide
  | fail "p₃: 두 값을 다시 계산한다 · Recompute both values for m₃."
example : (once m₁, twice m₁) = p₁ := probe₁
example : (once m₂, twice m₂) = p₂ := probe₂
example : (once m₃, twice m₃) = p₃ := probe₃
#print axioms m₁
#print axioms m₂
#print axioms m₃
#print axioms p₁
#print axioms p₂
#print axioms p₃
#print axioms probe₁
#print axioms probe₂
#print axioms probe₃
