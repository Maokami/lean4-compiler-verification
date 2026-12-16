import Chapter00
open Chapter00

example : entries (2, 3) = 6 ∧ swapShape (2, 3) = (3, 2) := logic₁
example : ∃ s : Shape, entries s = 9 ∧ IsSquare s := logic₂
example : ∀ {s : Shape}, (∃ t : Shape, s = swapShape t ∧ IsSquare t) → IsSquare s := logic₃
#print axioms logic₁
#print axioms logic₂
#print axioms logic₃
