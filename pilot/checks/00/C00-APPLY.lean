import Chapter00
open Chapter00

example : ∀ s : Shape, IsSquare s → IsSquare (swapShape s) := apply₁
example : ∀ {s : Shape}, 0 < s.1 → 0 < s.2 → 0 < totalEntries [s, swapShape s] := apply₂
#print axioms apply₁
#print axioms apply₂
