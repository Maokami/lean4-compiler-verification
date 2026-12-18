import Chapter05

open Chapter02 (Expr)
open Chapter04
open Chapter05

-- (1) 규칙 한 번마다 크기가 준다 · One rewrite step makes the expression smaller
theorem rewrites_size_lt {u v : Expr} (h : Rewrites u v) : size v < size u := sorry

-- (2) 여러 걸음은 크기를 늘리지 않는다 · Zero or more steps never make it larger
theorem steps_size_le {u v : Expr} (h : Steps u v) : size v ≤ size u := sorry
