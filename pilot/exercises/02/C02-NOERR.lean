import Chapter02

open Chapter01 (transpose scaleMatrix)
open Chapter02

theorem seval_no_error (ρ : Env) (e : SExpr) (h : SAddFree e) :
    ∃ m, seval ρ e = .ok m := sorry
