import Chapter10

open Chapter02 (Expr Env Result)
open Chapter03 (Evaluates)
open Chapter04 (D ρA)
open Chapter06 (Instr Stack)
open Chapter07 (compile)
open Chapter09 (State MStep MStar)
open Chapter10 (Matches)

inductive NdStep (ρ : Env) : State → State → Prop where
  | base {σ τ : State} : MStep ρ σ τ → NdStep ρ σ τ
  | wrongLoad (x : String) (c : List Instr) (s : Stack) :
      NdStep ρ (.run (.load x :: c) s) (.run c (D :: s))

inductive NdStar (ρ : Env) : State → State → Prop where
  | refl (σ : State) : NdStar ρ σ σ
  | step {σ₁ σ₂ σ₃ : State} :
      NdStep ρ σ₁ σ₂ → NdStar ρ σ₂ σ₃ → NdStar ρ σ₁ σ₃

theorem liftStar {ρ : Env} {σ₁ σ₂ : State} (h : MStar ρ σ₁ σ₂) :
    NdStar ρ σ₁ σ₂ := by
  induction h with
  | refl σ => exact .refl σ
  | step hs _ ih => exact .step (.base hs) ih

theorem ndReachWrong : NdStar ρA (.run (compile (.var "x")) []) (.run [] [D]) := by
  sorry

theorem ndBackwardFails :
    ¬ ∃ R, Evaluates ρA (.var "x") R ∧ Matches [] [] R (.run [] [D]) := by
  sorry

theorem ndForward {ρ : Env} {e : Expr} {R : Result}
    (h : Evaluates ρ e R) (k : List Instr) (s : Stack) :
    ∃ σ, NdStar ρ (.run (compile e ++ k) s) σ ∧ Matches k s R σ := by
  sorry
