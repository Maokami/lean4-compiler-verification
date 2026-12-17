import Chapter07

open Chapter02 (Expr Env eval EvalError)
open Chapter04 (ρD bigE)
open Chapter05 (opt)
open Chapter06 (Instr Stack run run_append observeStack)
open Chapter07 (compile optimized_after)

theorem reject (ρ : Env) (e : Expr) (d : EvalError) (h : eval ρ e = .error d)
    (s prepared : Stack) (setup k : List Instr)
    (ready : run ρ setup s = .ok prepared) :
    run ρ (setup ++ (compile (opt e) ++ k)) s = .error (.eval d) := sorry

-- ready가 없으면 거짓이다 · false without ready
theorem ready_needed :
    ¬ ∀ (ρ : Env) (e : Expr) (d : EvalError) (s : Stack) (setup k : List Instr),
        eval ρ e = .error d →
          run ρ (setup ++ (compile (opt e) ++ k)) s = .error (.eval d) := sorry
