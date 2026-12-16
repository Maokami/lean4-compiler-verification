import Chapter05

open Chapter02 (Expr)
open Chapter04
open Chapter05

-- (2a)
theorem opt_fixed (e : Expr) (h : NoPair e) : opt e = e := sorry

-- (2b)
theorem opt_idem (e : Expr) : opt (opt e) = opt e := sorry
