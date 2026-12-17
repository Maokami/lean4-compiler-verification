import Chapter02
namespace CheckC02Noerr

open Chapter02

example (ρ : Env) (e : SExpr) (h : SAddFree e) : ∃ m, seval ρ e = .ok m :=
  seval_no_error ρ e h

end CheckC02Noerr

#print axioms seval_no_error
