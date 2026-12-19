import Chapter08

open Chapter04 (B)
open Chapter07 (nested)
open Chapter08 (Shape shapeOf ΓA ΓD)

-- Γ_A에서 nested의 모양 · the shape of nested under Γ_A
def nestedOnA : Option Shape := sorry

-- Γ_D에서 nested의 모양 · the shape of nested under Γ_D
def nestedOnD : Option Shape := sorry

-- Γ_A에서 T(x) + T(⟨B⟩)의 모양 · the shape of T(x) + T(⟨B⟩) under Γ_A
def transSumOnA : Option Shape := sorry
