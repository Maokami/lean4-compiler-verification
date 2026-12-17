import Chapter03
namespace CheckC03Det

open Chapter02
open Chapter03

example {ρ : Env} {e : Expr} {R₁ R₂ : Result}
    (h₁ : EvaluatesRight ρ e R₁) (h₂ : EvaluatesRight ρ e R₂) : R₁ = R₂ :=
  evaluatesRight_deterministic h₁ h₂

end CheckC03Det

#print axioms evaluatesRight_deterministic
