import Chapter00
open Chapter00

-- `rfl_closes% P` is `true` exactly when `intros; rfl` proves `P`, as the starter asks to try.
local macro "rfl_closes% " p:term : term =>
  `((by first | exact (fun (_ : $p) => true) (by intros; rfl) | exact false : Bool))

private def judged : List Bool :=
  [rfl_closes% (swapShape (swapShape (2, 3)) = (2, 3)),
   rfl_closes% (∀ l : List Shape, totalEntries ([] ++ l) = totalEntries l),
   rfl_closes% (∀ l : List Shape, totalEntries (l ++ []) = totalEntries l),
   rfl_closes% (∀ s : Shape, entries (swapShape s) = entries s)]

example : closesByRfl.length = 4 := by
  first
  | decide
  | fail "closesByRfl: 등식 (a)–(d)마다 값 하나, 모두 넷 · One value for each of the equations (a)–(d), four in all."
example : closesByRfl = judged := by
  first
  | decide
  | fail "closesByRfl: 양변을 정의대로 계산해 같은 항에 닿는지 다시 본다 · Compute both sides by the definitions and check whether they reach the same term."
example : swapShape (swapShape (2, 3)) = (2, 3) := rfl_a
example : ∀ l : List Shape, totalEntries ([] ++ l) = totalEntries l := rfl_b
example : ∀ l : List Shape, totalEntries (l ++ []) = totalEntries l := rfl_c
example : ∀ s : Shape, entries (swapShape s) = entries s := rfl_d
#print axioms closesByRfl
#print axioms rfl_a
#print axioms rfl_b
#print axioms rfl_c
#print axioms rfl_d
