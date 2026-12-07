import Chapter06.Core

open Chapter02 Chapter04 Chapter05 Chapter06

theorem reject (ρ : Env) (e : Expr) (err : EvalError) (h : eval ρ e = .error err)
    (s prepared : Stack) (setup k : List Instr)
    (ready : run ρ setup s = .ok prepared) :
    run ρ (setup ++ (compile (walk cancelPair e) ++ k)) s = .error (.eval err) := by
  rw [run_append, ready]
  change run ρ (compile (walk cancelPair e) ++ k) prepared = _
  rw [compile_correct, fold_value, h]
