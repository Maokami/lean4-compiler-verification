import Chapter09

open Chapter09 (State MStep Final)

theorem nonfinalSteps {ρ : Chapter02.Env} {σ : State} (h : ¬ Final σ) :
    ∃ σ', MStep ρ σ σ' := by
  sorry
