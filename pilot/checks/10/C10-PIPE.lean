import Chapter10

open Chapter01 (shape)
open Chapter02 (Expr Env eval)
open Chapter05 (opt)
open Chapter06 (Instr Stack)
open Chapter07 (compile)
open Chapter08 (Shape ShapeEnv Fits HasShape)
open Chapter09 (State MStar Final)

example {Γ : ShapeEnv} {ρ : Env} {e : Expr} {sh : Shape}
    (hfit : Fits Γ ρ) (h : HasShape Γ e sh) (k : List Instr) (s : Stack) :
    ∃ m, eval ρ e = .ok m ∧ shape m = sh ∧
      MStar ρ (.run (compile (opt e) ++ k) s) (.run k (m :: s)) :=
  compilerChain hfit h k s

example {Γ : ShapeEnv} {ρ : Env} {e : Expr} {sh : Shape}
    {s : Stack} {σ : State}
    (hfit : Fits Γ ρ) (h : HasShape Γ e sh)
    (hrun : MStar ρ (.run (compile (opt e)) s) σ) (hf : Final σ) :
    ∃ m, eval ρ e = .ok m ∧ shape m = sh ∧ σ = .run [] (m :: s) :=
  compilerChainFinal hfit h hrun hf

#print axioms compilerChain
#print axioms compilerChainFinal
