import Chapter10

open Chapter01 (Matrix transpose)
open Chapter02 (Expr Env EvalError)
open Chapter06 (Instr Stack)
open Chapter07 (compile)
open Chapter09 (MStar)
open Chapter10 (Matches)

example (ρ : Env) (m : Matrix) (k : List Instr) (s : Stack) :
    ∃ σ, MStar ρ (.run (compile (.lit m) ++ k) s) σ ∧ Matches k s (.ok m) σ :=
  forwardLit ρ m k s

example {ρ : Env} {e : Expr} {m : Matrix} (k : List Instr) (s : Stack)
    (ih : ∀ k' s', ∃ σ, MStar ρ (.run (compile e ++ k') s') σ ∧
      Matches k' s' (.ok m) σ) :
    ∃ σ, MStar ρ (.run (compile (.trans e) ++ k) s) σ ∧
      Matches k s (.ok (transpose m)) σ :=
  forwardTransOk k s ih

example {ρ : Env} {e : Expr} {d : EvalError} (k : List Instr) (s : Stack)
    (ih : ∀ k' s', ∃ σ, MStar ρ (.run (compile e ++ k') s') σ ∧
      Matches k' s' (.error d) σ) :
    ∃ σ, MStar ρ (.run (compile (.trans e) ++ k) s) σ ∧
      Matches k s (.error d) σ :=
  forwardTransError k s ih

#print axioms forwardLit
#print axioms forwardTransOk
#print axioms forwardTransError
