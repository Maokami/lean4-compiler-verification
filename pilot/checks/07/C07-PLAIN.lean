import Chapter05
open Chapter02 (Expr Env eval)
open Chapter04 (Instr Stack run)
open Chapter05 (compile)

example (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile e ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error d => .error (.eval d) :=
  compile_after ρ e s k

#print axioms compile_after
