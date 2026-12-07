import Redesign05

/-!
# 5장 Exercise: 코드 생성의 정확성

본문의 정의와 정리를 바로 써 보는 손 실행·반례·짧은 Lean 증명이다. 각 문항의 `sorry`를 채운다.
풀이는 `redesign/ch05/answers/Exercise.lean`에 있다. 관찰 값을 채우기 전에 스택을 종이에 먼저 그려 보자.

실행: `redesign/`에서 `lake env lean ch05/sheets/Exercise.lean` (`sorry`가 남아 있으면 경고가 난다).
-/

namespace Redesign05

open Chapter01 (Matrix transpose)
open Chapter02 (Expr Env eval)
open Redesign03 (A B D ρA ρD sumExpr bigE opt)
open Redesign04 (Instr Stack VMError run Observation observeStack)

/-! ## 문항 1　세 저장 스택 (구판 C06-PREDICT)

호출자는 `x = A`인 환경에서 접은 `E`의 코드 뒤에 `add`를 붙인다. 생성 코드가 끝나면 스택 맨 위에 `S`가 놓이고,
그 아래는 호출자가 저장해 둔 스택이다. 세 저장 스택 `[A]`, `[]`, `[D]`에서 최종 관찰을 종이로 먼저 예측한 뒤 채운다.
어느 경우든 생성 코드는 성공한다(정리 5.2). 실패가 있다면 그것은 후속 `add`의 것이다.
-/

def trial (s : Stack) : Observation :=
  observeStack (run ρA (compile (opt bigE) ++ [.add]) s)

/-- (1a) 저장 스택 `[A]`: `add`는 아래의 `A`를 왼쪽, 위의 `S`를 오른쪽으로 더한다. -/
def savedA : Observation := sorry

/-- (1b) 빈 저장 스택. -/
def savedNone : Observation := sorry

/-- (1c) 저장 스택 `[D]`. -/
def savedD : Observation := sorry

theorem ex1a : trial [A] = savedA := sorry
theorem ex1b : trial [] = savedNone := sorry
theorem ex1c : trial [D] = savedD := sorry

/-! (1d) 아래 등식의 오른쪽은 `x = D`, 빈 저장 스택에서 같은 코드를 실행한 것이다. 두 실행이 같은 관찰을 낸다는 것을
확인하고, 각 오류를 낸 명령이 생성 코드의 `add`인지 후속 코드의 `add`인지 종이에 적는다.
-/

theorem ex1d : trial [D] = observeStack (run ρD (compile (opt bigE) ++ [.add]) []) := sorry

/-! ## 문항 2　후속 코드를 잃어버린 구현 (구판 C06-RESUME)

`buggy`는 접은 식의 코드 뒤에 전치를 붙이지만 호출자가 준 `k`를 버린다.
(2a) `e = ⟨D⟩`, `s = []`, `k = [add]`에서 `buggy`의 실제 결과와 `k`까지 실행했을 때의 기대 결과를 채운다.
(2b) 명령열의 구조가 다르다는 것을 등식의 부정으로 보인다.
(2c) `program`을 고치고, 명령열의 구조 등식 `program_code`와 실행의 등식 `resume`을 증명한다.
-/

def buggy (e : Expr) (_k : List Instr) : List Instr :=
  compile (opt e) ++ [.transpose]

def buggyResult : Observation := sorry

def expectedResult : Observation := sorry

theorem ex2a : observeStack (run ρA (buggy (.lit D) [.add]) []) = buggyResult := sorry

theorem ex2a_expected : observeStack (run ρA (compile (opt (.lit D)) ++ (.transpose :: [.add])) []) =
    expectedResult := sorry

theorem ex2b : buggy (.lit D) [.add] ≠ compile (opt (.lit D)) ++ (.transpose :: [.add]) := sorry

def program (e : Expr) (k : List Instr) : List Instr :=
  sorry

theorem program_code (e : Expr) (k : List Instr) :
    program e k = compile (opt e) ++ ([.transpose] ++ k) := sorry

theorem resume (ρ : Env) (e : Expr) (m : Matrix) (h : eval ρ e = .ok m)
    (s : Stack) (k : List Instr) :
    run ρ (program e k) s = run ρ k (transpose m :: s) := sorry

/-! ## 문항 3　오른쪽 코드는 어디서 시작하는가

§5.2의 `nested = ⟨B⟩ + (x + ⟨B⟩)`를 시작 스택 `[D]`, `x = A`에서 실행한다.
(3a) 오른쪽 피연산자의 코드가 시작하기 직전의 스택을 채운다. (3b) 최종 스택을 채운다.
(3c) 임의의 시작 스택에서 생성 코드가 그 스택 위에 값 하나만 올린다는 것을 정리 5.2로 보인다.
-/

def beforeRight : Observation := sorry

def finalNested : Observation := sorry

theorem ex3a : observeStack (run ρA [.push B] [D]) = beforeRight := sorry

theorem ex3b : observeStack (run ρA (compile nested) [D]) = finalNested := sorry

theorem ex3c (s : Stack) : ∃ m, run ρA (compile nested) s = .ok (m :: s) := sorry

/-! ## 문항 4　덧셈 하나에서 본 `rightFirst`

`x + ⟨B⟩`에는 덧셈이 하나뿐이다. `x = D`에서 두 생성기의 결과를 채우고, 둘의 차이가 §5.5의 두 변화
(먼저 번역하는 자식, 스택에서 읽는 피연산자의 순서) 가운데 어느 것에서 오는지 종이에 적는다.
-/

def leftFirstError : Observation := sorry

def rightFirstError : Observation := sorry

theorem ex4a : observeStack (run ρD (compile sumExpr) []) = leftFirstError := sorry

theorem ex4b : observeStack (run ρD (rightFirst sumExpr) []) = rightFirstError := sorry

/-! ## 문항 5　최적화 없는 정리 5.3

정리 5.3의 `calc`에서 3장의 동치를 쓰는 셋째 줄을 빼면 최적화하지 않은 코드에 대한 같은 정리를 얻는다.
정리 4.3과 정리 5.2만으로 `calc`를 써서 증명한다.
-/

theorem compile_after (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile e ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error d => .error (.eval d) := sorry

end Redesign05
