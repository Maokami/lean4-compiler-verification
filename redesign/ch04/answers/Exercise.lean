import Redesign04

/-! 첫 연습의 스택은 각각 `[A]`, `[B, D]`, `[B, A]`다. 두 번째 스택에서 왼쪽 값은 `D`다. -/
/-!
# 제4장 Exercise · 두 피연산자가 만나는 자리

물음마다 명령 직전의 스택을 종이에 적은 다음 풀이와 대조한다. 스택은 맨 위부터 쓴다.
실행할 때는 `redesign/`에서 `lake env lean ch04/answers/Exercise.lean`을 사용한다.
-/

namespace Redesign04.Exercise

open Chapter01 (transpose)
open Redesign03 (A B D ρA ρD)

/-!
## 연습 1 · add 직전에 무엇이 있는가

(1a) 빈 스택에서 `[load x, add]`를 실행한다. `x = A`이면 값 하나가 오른다.
(1b) `x = D`에서 접은 코드의 `add` 직전 스택에는 어떤 두 값이 있는가?
(1c) `x = A`에 같은 접은 코드를 실행한다. `add` 직전의 두 값과 실행 뒤의 꼭대기를 적는다.
각 오류가 요구한 개수 또는 검사한 두 모양을 순서까지 써 보라.
-/

example : run ρA shortCode [] = .error (.stackUnderflow 2) := rfl

example : run ρD foldedCode [] = .error (.eval (.shapeMismatch (3, 1) (2, 3))) := rfl

example : run ρA foldedCode [] = .ok [S] := rfl

/-!
## 연습 2 · 준비 코드와 뒤이어 실행할 명령

`prepare`는 접은 코드의 앞 두 명령이다. 시작 스택 `[D]`에서 준비가 끝나면 무엇이 남는가?
`combine`을 붙여 그 스택에서 합을 구한 뒤 전치한다. 처음부터 있었던 `D`의 위치도 확인하라.
준비 후의 스택을 다시 계산하는 대신 정리 4.3으로 앞뒤를 나눈 다음, 바로 앞의 결과를 쓰라.
-/

/-! 준비가 끝나면 `[B, A, D]`다. 결합 명령 두 개는 `[S, D]`를 거쳐 `[τ(S), D]`에 이른다. -/

def prepare : List Instr := [.load "x", .push B]
def combine : List Instr := [.add, .transpose]

theorem prepare_on_D : run ρA prepare [D] = .ok [B, A, D] := rfl

example : run ρA (prepare ++ combine) [D] = .ok [transpose S, D] := by
  rw [run_append, prepare_on_D]
  rfl

/-!
## 연습 3 · 같은 후속 코드, 두 실패 위치

빈 스택에서 접은 코드 뒤에 `[add]`를 붙인다. 두 환경 중 어느 쪽에서 첫 번째 `add`가 실패하는가?
나머지 환경에서 첫 번째 `add`까지 성공하는 스택을 적고, 다음 `add`가 낼 오류를 예상하라.
두 등식을 정리 4.3 또는 그 따름을 써서 증명한다.
-/

/-!
`ρA`에서는 첫 합 뒤 `[S]`가 되어 두 번째 `add`가 스택 부족을 낸다.
`ρD`에서는 첫 `add`의 모양 오류가 최종 결과다. 두 번째 `add`를 시작할 스택은 생기지 않는다.
-/

example :
    run ρA (foldedCode ++ [.add]) [] = .error (.stackUnderflow 2) := by
  have h : run ρA foldedCode [] = .ok [S] := rfl
  rw [run_append, h]
  rfl

example :
    run ρD (foldedCode ++ [.add]) [] =
      .error (.eval (.shapeMismatch (3, 1) (2, 3))) := by
  exact run_append_error ρD foldedCode [.add] [] _ rfl

end Redesign04.Exercise
