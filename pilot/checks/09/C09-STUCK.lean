import Chapter09

open Chapter09 (State MStep Final)

example {ρ : Chapter02.Env} {σ : State} (h : ¬ Final σ) :
    ∃ σ', MStep ρ σ σ' := nonfinalSteps h

#print axioms nonfinalSteps
