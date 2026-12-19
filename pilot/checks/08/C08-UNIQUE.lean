import Chapter08
open Chapter02 (Expr)
open Chapter08 (Shape ShapeEnv HasShape)

example {Γ : ShapeEnv} {e : Expr} {s₁ s₂ : Shape}
    (h₁ : HasShape Γ e s₁) (h₂ : HasShape Γ e s₂) : s₁ = s₂ :=
  unique_by_rules h₁ h₂

#print axioms unique_by_rules
