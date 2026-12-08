import Chapter05

open Chapter02 (Expr Env eval EvalError)
open Chapter03 (ρD bigE opt)
open Chapter04 (Instr Stack run run_append observeStack)
open Chapter05 (compile optimized_after)

theorem reject (ρ : Env) (e : Expr) (d : EvalError) (h : eval ρ e = .error d)
    (s prepared : Stack) (setup k : List Instr)
    (ready : run ρ setup s = .ok prepared) :
    run ρ (setup ++ (compile (opt e) ++ k)) s = .error (.eval d) := sorry

-- ready가 없으면 거짓이다 · false without ready
theorem ready_needed :
    ¬ ∀ (ρ : Env) (e : Expr) (d : EvalError) (s : Stack) (setup k : List Instr),
        eval ρ e = .error d →
          run ρ (setup ++ (compile (opt e) ++ k)) s = .error (.eval d) := sorry
