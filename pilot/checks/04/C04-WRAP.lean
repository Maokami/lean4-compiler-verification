import Chapter04
namespace CheckC04Wrap

open Chapter01 (Matrix)
open Chapter02 (Expr)

example (m : Matrix) : wrapVars (.lit m) = .lit m := rfl
example (x : String) : wrapVars (.var x) = .trans (.trans (.var x)) := rfl
example (e : Expr) : wrapVars (.trans e) = .trans (wrapVars e) := rfl
example (l r : Expr) : wrapVars (.add l r) = .add (wrapVars l) (wrapVars r) := rfl

example (e : Expr) : Chapter04.Steps (wrapVars e) e := wrap_steps e
example (e : Expr) : wrapVars e ≈ e := wrap_equiv e

end CheckC04Wrap

#print axioms wrap_steps
#print axioms wrap_equiv
