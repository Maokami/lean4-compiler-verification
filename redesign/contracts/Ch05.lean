import Redesign05
/-!
# 5장의 결론 (통합 계약)

5장은 4장의 기계와 3장의 최적화기를 그대로 import해야 한다. 아래 예가 컴파일되면
`compile`의 대상이 `Redesign04.Instr`이고 정리 5.3이 `Redesign03.opt`에 대한 진술임이 확인된다.
-/
open Chapter02 (Env Expr eval)
open Redesign04 (Instr Stack run)

example : Expr → List Instr := Redesign05.compile

-- 정리 5.2.
example (ρ : Env) (e : Expr) (s : Stack) :
    run ρ (Redesign05.compile e) s =
      match eval ρ e with
      | .ok m => .ok (m :: s)
      | .error d => .error (.eval d) := Redesign05.compile_stack ρ e s

-- 정리 5.3.
example (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (Redesign05.compile (Redesign03.opt e) ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error d => .error (.eval d) := Redesign05.optimized_after ρ e s k
