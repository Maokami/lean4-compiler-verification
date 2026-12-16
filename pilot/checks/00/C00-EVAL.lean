import Chapter00
open Chapter00

example : eval₁ = swapShape (entries (2, 3), 4) := by
  first
  | decide
  | fail "eval₁: entries (2, 3)를 먼저 계산하고 두 성분을 맞바꾼다 · Compute entries (2, 3) first, then swap the two components."
example : eval₂ = totalEntries [(2, 3), swapShape (2, 3), (1, 1)] := by
  first
  | decide
  | fail "eval₂: 세 모양의 원소 수를 각각 계산해 더한다 · Count the entries of each of the three shapes and add them."
example : eval₃ = entryCounts [(3, 1), (0, 5)] := by
  first
  | decide
  | fail "eval₃: 모양마다 원소 수 하나를 리스트에 남긴다 · Keep one entry count per shape in the list."
example : swapShape (entries (2, 3), 4) = eval₁ := eval₁_check
example : totalEntries [(2, 3), swapShape (2, 3), (1, 1)] = eval₂ := eval₂_check
example : entryCounts [(3, 1), (0, 5)] = eval₃ := eval₃_check
#print axioms eval₁
#print axioms eval₂
#print axioms eval₃
#print axioms eval₁_check
#print axioms eval₂_check
#print axioms eval₃_check
