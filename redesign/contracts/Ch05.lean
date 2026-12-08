import Redesign05
import Redesign02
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

-- 2장의 `competing`과 5장이 쓰는 pilot `Chapter06.competing`은 같은 식이고, 세 순서의 첫 오류가 서로 다르다.
-- 소스 평가(정의 2.1)와 정리 5.2의 compile: 왼쪽 합의 (2×3, 3×1).
-- 2장 evalRight(평가 순서만 오른쪽부터): 오른쪽 합의 (3×2, 3×1).
-- 5장 rightFirst(평가 순서와 스택 피연산자 순서가 모두 바뀜): 오른쪽 합을 뒤집은 (3×1, 3×2).
example : Chapter06.competing = Redesign02.competing := rfl
example : eval Redesign02.ρA Redesign02.competing = .error (.shapeMismatch (2, 3) (3, 1)) := rfl
example : Redesign02.evalRight Redesign02.ρA Redesign02.competing = .error (.shapeMismatch (3, 2) (3, 1)) := rfl
example : run Redesign03.ρA (Redesign05.compile Chapter06.competing) [] =
    .error (.eval (.shapeMismatch (2, 3) (3, 1))) := rfl
example : run Redesign03.ρA (Redesign05.rightFirst Chapter06.competing) [] =
    .error (.eval (.shapeMismatch (3, 1) (3, 2))) := rfl
