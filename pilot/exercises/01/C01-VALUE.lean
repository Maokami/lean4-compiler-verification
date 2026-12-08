import Chapter01

open Chapter01

theorem value_three (ρ : Env) (e : Expr) :
    value ρ (.trans (.trans (.trans e))) = value ρ (.trans e) := by
  sorry
