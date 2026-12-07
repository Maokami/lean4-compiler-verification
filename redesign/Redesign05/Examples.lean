import Redesign05.Core
import Redesign04.Examples
import Chapter06.Start

/-!
# 5장의 관통 예제와 반례 (개편판)

본문의 손계산·손 실행·반례가 실제로 성립함을 `rfl`, `#guard`, 정리로 고정한다.
수치를 바꾸려면 본문의 해당 표와 이 파일을 함께 바꾼다. 실행 결과는 4장의 `observeStack`으로 읽고,
`competing`은 구판 pilot `Chapter06.Start`의 정의를 그대로 쓴다.
-/

namespace Redesign05

open Chapter01 (Matrix transpose view)
open Chapter02 (Expr Env eval addMatrices observe)
open Redesign03 (A B D ρA ρD sumExpr bigE opt)
open Redesign04 (Instr Stack VMError step run run_append Observation observeStack)
open Chapter06 (competing)

/-! ## §5.1 `E`의 두 코드 -/

-- book:two_codes
example : compile bigE =
    [.load "x", .push B, .add, .transpose, .transpose] := rfl

example : compile (opt bigE) = [.load "x", .push B, .add] := rfl
-- book:end

/-! ## §5.1 손 실행: 시작 스택 `[D]`, 후속 코드 `[transpose]`, `x = A` -/

-- book:handRun
#guard observeStack (run ρA (compile (opt bigE)) [D]) ==
  .ok [((2, 3), [[-1, 0, 1], [2, 3, 4]]), ((3, 1), [[2], [1], [0]])]

#guard observeStack (run ρA (compile (opt bigE) ++ [.transpose]) [D]) ==
  .ok [((3, 2), [[-1, 2], [0, 3], [1, 4]]), ((3, 1), [[2], [1], [0]])]
-- book:end

-- 접기 전의 다섯 명령도 같은 스택을 남긴다(정리 5.2와 3장의 E ≈ x + ⟨B⟩).
#guard observeStack (run ρA (compile bigE ++ [.transpose]) [D]) ==
  .ok [((3, 2), [[-1, 2], [0, 3], [1, 4]]), ((3, 1), [[2], [1], [0]])]
-- 한 명령씩: [D] → [A, D] → [B, A, D] → [S, D]
#guard observeStack (run ρA [.load "x"] [D]) ==
  .ok [((2, 3), [[-2, -1, 0], [1, 2, 3]]), ((3, 1), [[2], [1], [0]])]
#guard observeStack (run ρA [.load "x", .push B] [D]) ==
  .ok [((2, 3), [[1, 1, 1], [1, 1, 1]]), ((2, 3), [[-2, -1, 0], [1, 2, 3]]), ((3, 1), [[2], [1], [0]])]
-- x = D이면 같은 코드가 add에서 소스와 같은 오류로 멈춘다.
#guard observeStack (run ρD (compile (opt bigE) ++ [.transpose]) [D]) ==
  .error (.eval (.shapeMismatch (3, 1) (2, 3)))

/-! ## §5.2 빈 스택에서만 시작하지 않는다 -/

-- book:nested
def nested : Expr := .add (.lit B) (.add (.var "x") (.lit B))

example : compile nested = [.push B, .load "x", .push B, .add, .add] := rfl
-- book:end

-- B + (x + B): 오른쪽 코드는 [B] 위에서 시작한다.
#guard observeStack (run ρA [.push B] []) == .ok [((2, 3), [[1, 1, 1], [1, 1, 1]])]
#guard observeStack (run ρA [.push B, .load "x", .push B, .add] []) ==
  .ok [((2, 3), [[-1, 0, 1], [2, 3, 4]]), ((2, 3), [[1, 1, 1], [1, 1, 1]])]
#guard observeStack (run ρA (compile nested) []) == .ok [((2, 3), [[0, 1, 2], [3, 4, 5]])]
#guard observeStack (run ρD (compile nested) []) == .error (.eval (.shapeMismatch (3, 1) (2, 3)))

/-! ## §5.3 시작 스택을 일반화하지 않으면 -/

-- 아래 가정은 `fail_if_success` 안에서만 쓰여 미사용 경고가 나므로 끈다.
set_option linter.unusedVariables false in
-- book:pitfall_generalize
example (ρ : Env) (r : Expr) (s : Stack) (a : Matrix)
    (ihR : run ρ (compile r) s =
      match eval ρ r with
      | .ok m => .ok (m :: s)
      | .error d => .error (.eval d)) :
    run ρ (compile r) (a :: s) =
      match eval ρ r with
      | .ok m => .ok (m :: a :: s)
      | .error d => .error (.eval d) := by
  fail_if_success rw [ihR]
  exact compile_stack ρ r (a :: s)
-- book:end

-- 아래 가정은 `fail_if_success` 안에서만 쓰여 미사용 경고가 나므로 끈다.
set_option linter.unusedVariables false in
-- book:pitfall_assoc
example (ρ : Env) (l r : Expr) (s : Stack)
    (ihL : ∀ s', run ρ (compile l) s' =
      match eval ρ l with
      | .ok m => .ok (m :: s')
      | .error d => .error (.eval d)) :
    run ρ (compile (.add l r)) s =
      match eval ρ (.add l r) with
      | .ok m => .ok (m :: s)
      | .error d => .error (.eval d) := by
  rw [compile, run_append]
  fail_if_success rw [ihL]
  rw [← run_append]
  exact compile_stack ρ (.add l r) s
-- book:end

/-! ## §5.4 정리 5.3의 세 호출 -/

-- book:three_calls
#guard observeStack (run ρA (compile (opt bigE) ++ [.transpose]) [D]) ==
  .ok [((3, 2), [[-1, 2], [0, 3], [1, 4]]), ((3, 1), [[2], [1], [0]])]
#guard observeStack (run ρA (compile (opt bigE) ++ [.add]) []) ==
  .error (.stackUnderflow 2)
#guard observeStack (run ρD (compile (opt bigE) ++ [.add]) []) ==
  .error (.eval (.shapeMismatch (3, 1) (2, 3)))
-- book:end

-- 같은 세 호출은 접기 전의 다섯 명령에서도 같다.
#guard observeStack (run ρA (compile bigE ++ [.add]) []) == .error (.stackUnderflow 2)
#guard observeStack (run ρD (compile bigE ++ [.add]) []) ==
  .error (.eval (.shapeMismatch (3, 1) (2, 3)))

/-! ## §5.5 왼쪽부터 번역해야 하는 이유 -/

-- book:competing
example : rightFirst competing =
    [.load "y", .load "x", .transpose, .add, .load "y", .load "x", .add, .add] := rfl

#guard observeStack (run ρA (compile competing ++ [.add]) []) ==
  .error (.eval (.shapeMismatch (2, 3) (3, 1)))
#guard observeStack (run ρA (rightFirst competing ++ [.add]) []) ==
  .error (.eval (.shapeMismatch (3, 1) (3, 2)))
-- book:end

-- 소스의 평가는 compile과 같은 오류를 낸다(정리 5.2의 오른쪽).
#guard observe ρA competing == .error (.shapeMismatch (2, 3) (3, 1))
-- 네 가지 합의 오류: 왼쪽 합과 오른쪽 합, 피연산자의 두 순서
#guard observe ρA (.add (.var "x") (.var "y")) == .error (.shapeMismatch (2, 3) (3, 1))
#guard observe ρA (.add (.var "y") (.var "x")) == .error (.shapeMismatch (3, 1) (2, 3))
#guard observe ρA (.add (.trans (.var "x")) (.var "y")) == .error (.shapeMismatch (3, 2) (3, 1))
#guard observe ρA (.add (.var "y") (.trans (.var "x"))) == .error (.shapeMismatch (3, 1) (3, 2))

-- book:rightFirst_wrong
theorem rightFirst_wrong :
    ¬ ∀ (ρ : Env) (e : Expr) (s : Stack),
        run ρ (rightFirst e) s =
          match eval ρ e with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d) := by
  intro h
  have same := congrArg observeStack (h ρA competing [])
  revert same
  decide
-- book:end

-- 덧셈 하나로도 피연산자 순서가 드러난다: x + ⟨B⟩, x = D
#guard observeStack (run ρD (rightFirst sumExpr) []) == .error (.eval (.shapeMismatch (2, 3) (3, 1)))
#guard observeStack (run ρD (compile sumExpr) []) == .error (.eval (.shapeMismatch (3, 1) (2, 3)))
-- 성공하는 입력에서는 같은 값을 낸다(동반 파일의 rightFirst_ok).
#guard observeStack (run ρA (rightFirst bigE) [D]) == observeStack (run ρA (compile bigE) [D])

/-! ## §5.6 경계 사례 -/

-- book:prepare
#guard observeStack (run ρD ([.transpose] ++ (compile (opt bigE) ++ [.add])) []) ==
  .error (.stackUnderflow 1)
#guard observeStack (run ρD ([.push B] ++ (compile (opt bigE) ++ [.add])) []) ==
  .error (.eval (.shapeMismatch (3, 1) (2, 3)))
-- book:end

-- 준비 코드가 값을 하나 남기면 ρA에서 후속 덧셈까지 성공한다: B + S
#guard observeStack (run ρA ([.push B] ++ (compile (opt bigE) ++ [.add])) []) ==
  .ok [((2, 3), [[0, 1, 2], [3, 4, 5]])]
-- 빈 후속 코드: 정리 5.3은 정리 5.2를 opt e에 쓴 것과 같다.
#guard observeStack (run ρA (compile (opt bigE) ++ []) []) ==
  .ok [((2, 3), [[-1, 0, 1], [2, 3, 4]])]

/-! ## §5.8 공리 확인 -/

-- book:axioms
#print axioms compile_stack
#print axioms compile_no_underflow
#print axioms optimized_after
-- book:end

end Redesign05
