import Chapter00
open Chapter00

example : ∀ n : Nat, entries (n, 2) = n + n := omega₁
example : ∀ s : Shape, s.1 + 2 ≤ s.2 → s.1 < s.2 := omega₂
example : ∀ n : Nat, totalEntries [(1, n), (n, 1)] = 2 * n := omega₃
#print axioms omega₁
#print axioms omega₂
#print axioms omega₃
