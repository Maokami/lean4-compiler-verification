import Redesign04
/-!
# 4장이 5장에 약속하는 선언 (통합 계약)

4장은 자기 스택 기계 `Redesign04.Instr`·`VMError`·`step`·`run`을 정의한다(pilot `Chapter05`와 다른 상수).
5장의 코드 생성은 이 타입을 쓴다. 환경과 소스 오류는 2장과 같은 `Chapter02.Env`·`EvalError`다.
-/
open Chapter01 (Matrix)
open Chapter02 (Env EvalError)
open Redesign04 (Instr Stack VMError step run)

example : Instr → Nat
  | .load (_ : String) => 0
  | .push (_ : Matrix) => 1
  | .transpose => 2
  | .add => 3

example : Stack = List Matrix := rfl
example : EvalError → VMError := VMError.eval
example : Nat → VMError := VMError.stackUnderflow
example : Env → List Instr → Stack → Except VMError Stack := run

-- 정리 4.3: 순차 실행.
example (ρ : Env) (p q : List Instr) (s : Stack) :
    run ρ (p ++ q) s = (run ρ p s >>= run ρ q) := Redesign04.run_append ρ p q s
