import Chapter02

open Chapter01 (transpose scaleMatrix transpose_scale)
open Chapter02

theorem seval_trans_scale (ρ : Env) (a : Int) (e : SExpr) :
    seval ρ (.trans (.scale a e)) = seval ρ (.scale a (.trans e)) := sorry
