import Chapter02
namespace CheckC02Scale

open Chapter02

example (ρ : Env) (a : Int) (e : SExpr) :
    seval ρ (.trans (.scale a e)) = seval ρ (.scale a (.trans e)) :=
  seval_trans_scale ρ a e

end CheckC02Scale

#print axioms seval_trans_scale
