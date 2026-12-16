import Chapter02
namespace CheckC02Branch

open Chapter02

example {ρ : Env} {e : SExpr} {R : Result} (h : SEvaluates ρ e R) : seval ρ e = R :=
  SEvaluates.toSeval h

example (ρ : Env) (e : SExpr) : SEvaluates ρ e (seval ρ e) :=
  seval_has_derivation ρ e

example {ρ : Env} {e : SExpr} {R : Result} : SEvaluates ρ e R ↔ seval ρ e = R :=
  sevaluates_iff

end CheckC02Branch

#print axioms SEvaluates.toSeval
#print axioms seval_has_derivation
#print axioms sevaluates_iff
