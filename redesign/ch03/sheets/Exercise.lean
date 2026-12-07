import Redesign03

/-!
# 3장 Exercise: 최적화와 의미 동치 (시범판)

본문의 정의를 바로 써 보는 손계산·반례·짧은 Lean 증명이다. 각 문항의 `sorry`를 채운다.
풀이는 `redesign/ch03/answers/Exercise.lean`에 있다. 풀기 전에 종이에 먼저 적어 보자.

실행: `redesign/`에서 `lake env lean ch03/sheets/Exercise.lean` (`sorry`가 남아 있으면 경고가 난다).
-/

namespace Redesign03

open Chapter01 (Matrix sample column transpose view)
open Chapter02 (Expr Env eval inputs observe Observation)

/-! ## 문항 1　손으로 적용하기

네 번 전치한 `T(T(T(T(x))))`와 `T(x) + T(⟨B⟩)`에 규칙과 `opt`를 손으로 적용한다.
먼저 종이에서 `opt`의 결과 식을 구하고, Lean이 같은 답을 내는지 확인하라.
-/

def four : Expr := .trans (.trans (.trans (.trans (.var "x"))))
def mixed : Expr := .add (.trans (.var "x")) (.trans (.lit B))

/-- (1a) `opt four`는 어떤 식인가? 두 쌍이 모두 사라졌는가? -/
def ex1aAnswer : Expr := sorry

theorem ex1a : opt four = ex1aAnswer := sorry

/-- (1b) `four`에서 `x`까지 가는 규칙의 열을 쓴다. 규칙을 두 번 쓴다. -/
theorem ex1b : Steps four (.var "x") := sorry

/-- (1c) `mixed`에는 지울 쌍이 없다. 그것을 `NoPair`로 확인하고 `opt mixed = mixed`를 보인다. -/
theorem ex1c : NoPair mixed := sorry

theorem ex1d : opt mixed = mixed := sorry

/-! ## 문항 2　문맥으로 읽기

`T(T(T(x)))`의 두 유도를 문맥 관점으로 쓴다. 규칙이 어느 쌍을 지우는지에 따라
구멍이 있는 문맥 `C`와 식 `d`가 달라진다. 첫째 유도는 뿌리에서 쌍을 지우고, 둘째는 `T` 한 겹 안에서 쌍을 지운다.
-/

def three : Expr := .trans (.trans (.trans (.var "x")))

/-- (2a) 뿌리에서 지우는 유도: `C`와 `d`를 정한다. -/
def ctxRoot : Ctx := sorry
def dRoot : Expr := sorry

theorem ex2a : three = plug ctxRoot (.trans (.trans dRoot)) ∧ .trans (.var "x") = plug ctxRoot dRoot :=
  sorry

/-- (2b) `T` 한 겹 안에서 지우는 유도. -/
def ctxInner : Ctx := sorry
def dInner : Expr := sorry

theorem ex2b : three = plug ctxInner (.trans (.trans dInner)) ∧ .trans (.var "x") = plug ctxInner dInner :=
  sorry

/-- (2c) `T(x) + T(y)`는 어떤 식으로도 더 고칠 수 없다. 역전 규칙으로 보인다.
힌트: `intro v h; cases h`로 `inL`·`inR` 두 경우만 남는다. -/
theorem ex2c (v : Expr) :
    ¬ Rewrites (.add (.trans (.var "x")) (.trans (.var "y"))) v := sorry

/-! ## 문항 3　결함을 드러내는 입력 고르기

후보 `dupLeft`는 덧셈의 오른쪽 자리에 왼쪽 식을 복제한다. 덧셈 `x + y`에서 이 결함이
(3a) 값의 원소 차이로, (3b) 오류의 소멸로 드러나는 `y`를 각각 고른다. `x`는 항상 `A`다.
-/

def dupLeft : Expr → Expr
  | .add l _ => .add l l
  | e => e

def probeAdd : Expr := .add (.var "x") (.var "y")

def trial (y : Matrix) : Observation × Observation :=
  (observe (inputs A y) probeAdd, observe (inputs A y) (dupLeft probeAdd))

def valuesDiffer : Observation × Observation → Bool
  | (.ok (a, es), .ok (b, fs)) => a == b && es != fs
  | _ => false

def errorDisappears : Observation × Observation → Bool
  | (.error _, .ok _) => true
  | _ => false

/-- (3a) 원래 식과 `dupLeft` 결과가 같은 모양이지만 원소가 다르게 성공하는 `y`. -/
def sameShapeY : Matrix := sorry

theorem ex3a : valuesDiffer (trial sameShapeY) = true := sorry

/-- (3b) 원래 식은 오류를 내는데 `dupLeft` 결과는 성공하는 `y`. -/
def badShapeY : Matrix := sorry

theorem ex3b : errorDisappears (trial badShapeY) = true := sorry

/-! ## 문항 4　대칭과 비대칭

(4a) 전치를 전부 지우는 `badDrop`을 `x`에 적용한 결과가 `T(x)`와 같아 보이는 정사각행렬 `blindM`과,
원소에서 갈라지는 정사각행렬 `sharpM`을 고른다.
(4b) §3.7의 셋째 진술을 다른 입력에서 재현한다. `x = xs`, `y = ys`일 때 `T(x)+T(y)`와 `T(x+y)`가 서로 다른
모양 쌍으로 실패하도록 `xs`, `ys`를 고른다.
-/

def blindM : Matrix := sorry
def sharpM : Matrix := sorry

theorem ex4a_blind :
    observe (inputs blindM blindM) (badDrop (.var "x")) =
      observe (inputs blindM blindM) (.trans (.var "x")) := sorry

theorem ex4a_sharp :
    observe (inputs sharpM sharpM) (badDrop (.var "x")) ≠
      observe (inputs sharpM sharpM) (.trans (.var "x")) := sorry

def xs : Matrix := sorry
def ys : Matrix := sorry

theorem ex4b :
    observe (inputs xs ys) distLeft ≠ observe (inputs xs ys) distRight := sorry

end Redesign03
