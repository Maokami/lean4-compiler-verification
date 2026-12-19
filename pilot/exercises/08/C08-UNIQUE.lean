import Chapter08

open Chapter02 (Expr)
open Chapter08 (Shape ShapeEnv HasShape)

-- 정리 8.4 없이, 규칙 귀납으로 · without Theorem 8.4, by rule induction
theorem unique_by_rules {Γ : ShapeEnv} {e : Expr} {s₁ s₂ : Shape}
    (h₁ : HasShape Γ e s₁) (h₂ : HasShape Γ e s₂) : s₁ = s₂ := sorry
