import Chapter10

open Chapter02 (Expr Env Result)
open Chapter03 (Evaluates)
open Chapter04 (D ρA)
open Chapter06 (Instr Stack)
open Chapter07 (compile)
open Chapter09 (State MStep)
open Chapter10 (Matches)

example {ρ : Env} {σ τ : State} (h : MStep ρ σ τ) : NdStep ρ σ τ :=
  NdStep.base h

example (ρ : Env) (x : String) (c : List Instr) (s : Stack) :
    NdStep ρ (.run (.load x :: c) s) (.run c (D :: s)) :=
  NdStep.wrongLoad x c s

example : NdStar ρA (.run (compile (.var "x")) []) (.run [] [D]) := ndReachWrong

example : ¬ ∃ R, Evaluates ρA (.var "x") R ∧ Matches [] [] R (.run [] [D]) :=
  ndBackwardFails

example {ρ : Env} {e : Expr} {R : Result}
    (h : Evaluates ρ e R) (k : List Instr) (s : Stack) :
    ∃ σ, NdStar ρ (.run (compile e ++ k) s) σ ∧ Matches k s R σ :=
  ndForward h k s

#print axioms ndReachWrong
#print axioms ndBackwardFails
#print axioms ndForward
