import Chapter07
open Chapter02 (Expr Env eval EvalError)
open Chapter05 (opt)
open Chapter06 (Instr Stack run)
open Chapter07 (compile)

example (ρ : Env) (e : Expr) (d : EvalError) (h : eval ρ e = .error d)
    (s prepared : Stack) (setup k : List Instr)
    (ready : run ρ setup s = .ok prepared) :
    run ρ (setup ++ (compile (opt e) ++ k)) s = .error (.eval d) :=
  reject ρ e d h s prepared setup k ready

example :
    ¬ ∀ (ρ : Env) (e : Expr) (d : EvalError) (s : Stack) (setup k : List Instr),
        eval ρ e = .error d →
          run ρ (setup ++ (compile (opt e) ++ k)) s = .error (.eval d) :=
  ready_needed

#print axioms reject
#print axioms ready_needed
