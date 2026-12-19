import Chapter07

open Chapter02 (Expr)
open Chapter05 (size)
open Chapter07 (compile rightFirst)

-- (1) compile의 길이 · The length of compile
theorem compile_length (e : Expr) : (compile e).length = size e := sorry

-- (2) rightFirst의 길이 · The length of rightFirst
theorem rightFirst_length (e : Expr) : (rightFirst e).length = size e := sorry
