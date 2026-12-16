import Chapter07
open Chapter02 (Expr Env eval)
open Chapter06 (Instr Stack run)
open Chapter07 (compile)

example (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile e ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error d => .error (.eval d) :=
  compile_after ρ e s k

#print axioms compile_after
