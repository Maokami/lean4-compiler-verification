import Chapter00
open Chapter00

example : ∀ l : List Shape, totalEntries (l ++ [(2, 3)]) = totalEntries l + entries (2, 3) := simp₁
example : ∀ s : Shape, totalEntries [s, swapShape s] = entries s + entries s := simp₂
#print axioms simp₁
#print axioms simp₂
