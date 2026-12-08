import Chapter03
namespace CheckC03Context

open Chapter02 (Expr)
open Chapter03 (B Ctx plug Rewrites)

example : nested = .trans (.add (.lit B) (.trans (.trans (.var "x")))) := rfl
example : pairs3 =
    .add (.trans (.trans (.var "y"))) (.trans (.trans (.trans (.var "x")))) := rfl

example : nested = plug ctxN (.trans (.trans dN)) ∧
    Expr.trans (.add (.lit B) (.var "x")) = plug ctxN dN := ex2a
example : Rewrites nested (.trans (.add (.lit B) (.var "x"))) := ex2a_rewrites

example : pairs3 = plug ctxL (.trans (.trans dL)) ∧
    pairs3 = plug ctxR (.trans (.trans dR)) ∧
    pairs3 = plug ctxI (.trans (.trans dI)) := ex2b
example : plug ctxR dR = plug ctxI dI := ex2b_same
example : plug ctxL dL ≠ plug ctxR dR := ex2b_differ

example : dR ≠ dI := by
  first
  | (intro h; simp only [dR, dI] at h; cases h; done)
  | fail "ctxR and ctxI must name two different positions: dR and dI are the same."

example (v : Expr) : ¬ Rewrites (.add (.trans (.var "x")) (.trans (.var "y"))) v :=
  ex2c v

end CheckC03Context

#print axioms ctxN
#print axioms dN
#print axioms ex2a
#print axioms ex2a_rewrites
#print axioms ex2b
#print axioms ex2b_same
#print axioms ex2b_differ
#print axioms ex2c
