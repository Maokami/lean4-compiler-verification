import Chapter03

open Chapter02
open Chapter03

theorem evaluatesRight_deterministic {ρ : Env} {e : Expr} {R₁ R₂ : Result}
    (h₁ : EvaluatesRight ρ e R₁) (h₂ : EvaluatesRight ρ e R₂) : R₁ = R₂ := sorry
