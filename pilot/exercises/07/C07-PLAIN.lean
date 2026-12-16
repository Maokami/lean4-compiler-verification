import Chapter07

open Chapter02 (Expr Env eval)
open Chapter06 (Instr Stack run run_append)
open Chapter07 (compile compile_stack)

-- 정리 6.3과 정리 7.2만으로, calc를 써서 · with Theorems 6.3 and 7.2 only, using calc
theorem compile_after (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile e ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error d => .error (.eval d) := sorry
