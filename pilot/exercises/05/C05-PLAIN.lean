import Chapter05

open Chapter02 (Expr Env eval)
open Chapter04 (Instr Stack run run_append)
open Chapter05 (compile compile_stack)

-- 정리 4.3과 정리 5.2만으로, calc를 써서 · with Theorems 4.3 and 5.2 only, using calc
theorem compile_after (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile e ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error d => .error (.eval d) := sorry
