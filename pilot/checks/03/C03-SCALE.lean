import Chapter03
namespace CheckC03Scale

open Chapter01 (Matrix transpose)
open Chapter02 (Env SExpr seval)
open Chapter03 (swalk scancel)

example (u v : SExpr) : SEquiv u v = ∀ ρ, seval ρ u = seval ρ v := rfl
example : Z23 = ⟨2, 3, fun _ _ => 0⟩ := rfl

example {ρ : Env} (f : SExpr → SExpr)
    (law : ∀ c, seval ρ (f c) = (seval ρ c).map transpose) (e : SExpr) :
    seval ρ (swalk f e) = seval ρ e := swalk_value f law e

-- The clauses that the starter gives.
example (m : Matrix) : SNoPair (.lit m) = True := rfl
example (x : String) : SNoPair (.var x) = True := rfl
example (l r : SExpr) : SNoPair (.add l r) = (SNoPair l ∧ SNoPair r) := rfl
example (d : SExpr) : SNoPair (.trans (.trans d)) = False := rfl
example (m : Matrix) : SNoPair (.trans (.lit m)) = SNoPair (.lit m) := rfl
example (x : String) : SNoPair (.trans (.var x)) = SNoPair (.var x) := rfl
example (l r : SExpr) : SNoPair (.trans (.add l r)) = SNoPair (.add l r) := rfl
example (a : Int) (e : SExpr) : SNoPair (.trans (.scale a e)) = SNoPair (.scale a e) := rfl

-- The scale clause decided in (5b). A failure prints this name, not the clause.
private def scaleClause (a : Int) (e : SExpr) : Prop := SNoPair (.scale a e) = SNoPair e

example : SNoPair (.scale 2 (.trans (.var "x"))) := by
  first
  | trivial
  | fail "SNoPair: a single transpose under a scale is not a pair."

example : ¬ SNoPair (.scale 2 (.add (.var "x") (.trans (.trans (.var "y"))))) := by
  first
  | exact fun h => h.2
  | fail "SNoPair: a pair deeper inside the child of a scale is still a pair."

example (a : Int) (e : SExpr) : scaleClause a e := by
  first
  | exact rfl
  | fail "SNoPair: the scale clause must find a pair at any depth of its child, as the add clause does."

example (e : SExpr) : SNoPair (swalk scancel e) := sopt_normal e
example : ¬ SNoPair (.scale 2 (.trans (.trans (.var "x")))) := scale_not_normal
example : ¬ SEquiv (.scale 0 (.add (.var "x") (.lit Chapter03.B))) (.lit Z23) :=
  zero_const_not_equiv

end CheckC03Scale

#print axioms swalk_value
#print axioms SNoPair
#print axioms sopt_normal
#print axioms scale_not_normal
#print axioms zero_const_not_equiv
