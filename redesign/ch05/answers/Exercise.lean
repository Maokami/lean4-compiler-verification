import Redesign05

/-!
# 5장 Exercise 풀이: 코드 생성의 정확성

시작 파일 `redesign/ch05/sheets/Exercise.lean`의 `sorry`만 채운 것이다. 블록 주석은 풀이 해설이다.

실행: `redesign/`에서 `lake env lean ch05/answers/Exercise.lean`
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
def savedA : Observation := /- A + S. 첫 행 −2−1, −1+0, 0+1 -/ .ok [((2, 3), [[-3, -1, 1], [3, 5, 7]])]

/-- (1b) 빈 저장 스택. -/
def savedNone : Observation := /- S 하나뿐이라 add가 두 값을 꺼내지 못한다 -/ .error (.stackUnderflow 2)

/-- (1c) 저장 스택 `[D]`. -/
def savedD : Observation := /- 왼쪽 D(3×1), 오른쪽 S(2×3) -/ .error (.eval (.shapeMismatch (3, 1) (2, 3)))

theorem ex1a : trial [A] = savedA := by decide
theorem ex1b : trial [] = savedNone := by decide
theorem ex1c : trial [D] = savedD := by decide

/-! (1d) 아래 등식의 오른쪽은 `x = D`, 빈 저장 스택에서 같은 코드를 실행한 것이다. 두 실행이 같은 관찰을 낸다는 것을
확인하고, 각 오류를 낸 명령이 생성 코드의 `add`인지 후속 코드의 `add`인지 종이에 적는다.
-/

theorem ex1d : trial [D] = observeStack (run ρD (compile (opt bigE) ++ [.add]) []) := by decide

/- 해설: trial [D]의 오류는 후속 add가 낸다. 생성 코드의 add는 A와 B를 더해 성공했다.
   ρD 쪽은 생성 코드의 add가 D와 B를 더하다 실패하고, 후속 add는 실행되지 않는다.
   관찰 값만으로는 어느 명령의 오류인지 알 수 없다. 정리 5.3은 실행을 두 부분으로 나눠 이를 구별한다. -/

/-! ## 문항 2　후속 코드를 잃어버린 구현 (구판 C06-RESUME)

`buggy`는 접은 식의 코드 뒤에 전치를 붙이지만 호출자가 준 `k`를 버린다.
(2a) `e = ⟨D⟩`, `s = []`, `k = [add]`에서 `buggy`의 실제 결과와 `k`까지 실행했을 때의 기대 결과를 채운다.
(2b) 명령열의 구조가 다르다는 것을 등식의 부정으로 보인다.
(2c) `program`을 고치고, 명령열의 구조 등식 `program_code`와 실행의 등식 `resume`을 증명한다.
-/

def buggy (e : Expr) (_k : List Instr) : List Instr :=
  compile (opt e) ++ [.transpose]

def buggyResult : Observation := /- τ(D)는 1×3 -/ .ok [((1, 3), [[2, 1, 0]])]

def expectedResult : Observation := /- τ(D) 하나 위에서 add -/ .error (.stackUnderflow 2)

theorem ex2a : observeStack (run ρA (buggy (.lit D) [.add]) []) = buggyResult := by decide

theorem ex2a_expected : observeStack (run ρA (compile (opt (.lit D)) ++ (.transpose :: [.add])) []) =
    expectedResult := by decide

theorem ex2b : buggy (.lit D) [.add] ≠ compile (opt (.lit D)) ++ (.transpose :: [.add]) := by
  /- 두 목록은 [push D, transpose]와 [push D, transpose, add]다. 셋째 칸에서 갈린다. -/
  intro h
  cases h

def program (e : Expr) (k : List Instr) : List Instr :=
  compile (opt e) ++ (.transpose :: k)

theorem program_code (e : Expr) (k : List Instr) :
    program e k = compile (opt e) ++ ([.transpose] ++ k) := by
  rfl

theorem resume (ρ : Env) (e : Expr) (m : Matrix) (h : eval ρ e = .ok m)
    (s : Stack) (k : List Instr) :
    run ρ (program e k) s = run ρ k (transpose m :: s) := by
  /- 정리 5.3을 후속 코드 transpose :: k에 쓰고, 소스가 m으로 성공한다는 가정을 대입한다.
     남는 run ρ (.transpose :: k) (m :: s)는 한 걸음 실행이므로 정의대로 계산된다. -/
  rw [program, optimized_after, h]
  rfl

/-! ## 문항 3　오른쪽 코드는 어디서 시작하는가

§5.2의 `nested = ⟨B⟩ + (x + ⟨B⟩)`를 시작 스택 `[D]`, `x = A`에서 실행한다.
(3a) 오른쪽 피연산자의 코드가 시작하기 직전의 스택을 채운다. (3b) 최종 스택을 채운다.
(3c) 임의의 시작 스택에서 생성 코드가 그 스택 위에 값 하나만 올린다는 것을 정리 5.2로 보인다.
-/

def beforeRight : Observation := /- push B 한 번 -/ .ok [((2, 3), [[1, 1, 1], [1, 1, 1]]), ((3, 1), [[2], [1], [0]])]

def finalNested : Observation := /- B + S -/ .ok [((2, 3), [[0, 1, 2], [3, 4, 5]]), ((3, 1), [[2], [1], [0]])]

theorem ex3a : observeStack (run ρA [.push B] [D]) = beforeRight := by decide

theorem ex3b : observeStack (run ρA (compile nested) [D]) = finalNested := by decide

theorem ex3c (s : Stack) : ∃ m, run ρA (compile nested) s = .ok (m :: s) := by
  /- eval ρA nested가 성공하므로 정리 5.2의 첫 가지가 m :: s를 준다. -/
  rw [compile_stack]
  exact ⟨_, rfl⟩

/-! ## 문항 4　덧셈 하나에서 본 `rightFirst`

`x + ⟨B⟩`에는 덧셈이 하나뿐이다. `x = D`에서 두 생성기의 결과를 채우고, 둘의 차이가 §5.5의 두 변화
(먼저 번역하는 자식, 스택에서 읽는 피연산자의 순서) 가운데 어느 것에서 오는지 종이에 적는다.
-/

def leftFirstError : Observation := /- 소스와 같은 순서 -/ .error (.eval (.shapeMismatch (3, 1) (2, 3)))

def rightFirstError : Observation := /- 피연산자 순서가 뒤집힘 -/ .error (.eval (.shapeMismatch (2, 3) (3, 1)))

theorem ex4a : observeStack (run ρD (compile sumExpr) []) = leftFirstError := by decide

theorem ex4b : observeStack (run ρD (rightFirst sumExpr) []) = rightFirstError := by decide

/- 해설: 두 잎은 모두 성공하므로 어느 자식을 먼저 번역하느냐는 이 식에서 결과를 바꾸지 않는다.
   차이는 add가 아래 값을 왼쪽으로 읽는 데서 온다. rightFirst는 B를 먼저 올려 B가 왼쪽이 된다. -/

/-! ## 문항 5　최적화 없는 정리 5.3

정리 5.3의 `calc`에서 3장의 동치를 쓰는 셋째 줄을 빼면 최적화하지 않은 코드에 대한 같은 정리를 얻는다.
정리 4.3과 정리 5.2만으로 `calc`를 써서 증명한다.
-/

theorem compile_after (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile e ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error d => .error (.eval d) := by
  calc run ρ (compile e ++ k) s
      = (run ρ (compile e) s >>= run ρ k) := Redesign04.run_append ρ _ k s
    _ = ((match eval ρ e with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d)) >>= run ρ k) := by rw [compile_stack]; rfl
    _ = _ := by cases eval ρ e <;> rfl

end Redesign05
