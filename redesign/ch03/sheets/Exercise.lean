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

§3.2는 규칙 유도를 문맥 `C`와 식 `d`의 쌍으로 읽는다. 본문의 예와 다른 두 식에서 직접 쌍을 구한다.
(2a) `T(⟨B⟩ + T(T(x)))`에서 지우는 쌍은 덧셈의 오른쪽 피연산자 안에 있고, 그 덧셈 전체가 전치 한 겹 아래에 있다.
문맥 `ctxN`과 식 `dN`을 정하고 같은 판단의 유도 항도 쓴다.
(2b) `T(T(y)) + T(T(T(x)))`에는 규칙을 적용할 위치가 셋이다. 위치마다 문맥과 식의 쌍(`ctxL, dL`, `ctxR, dR`, `ctxI, dI`)을 쓰고,
한 걸음 뒤의 식이 몇 가지인지 센다.
(2c) `T(x) + T(y)`는 어떤 식으로도 더 고칠 수 없다. 이를 역전 규칙으로 보인다.
-/

def nested : Expr := .trans (.add (.lit B) (.trans (.trans (.var "x"))))

def ctxN : Ctx := sorry
def dN : Expr := sorry

theorem ex2a : nested = plug ctxN (.trans (.trans dN)) ∧
    Expr.trans (.add (.lit B) (.var "x")) = plug ctxN dN := sorry

theorem ex2a_rewrites : Rewrites nested (.trans (.add (.lit B) (.var "x"))) := sorry

def pairs3 : Expr := .add (.trans (.trans (.var "y"))) (.trans (.trans (.trans (.var "x"))))

/-- 왼쪽 피연산자의 쌍. -/
def ctxL : Ctx := sorry
def dL : Expr := sorry

/-- 오른쪽 세 겹에서 뿌리의 쌍. -/
def ctxR : Ctx := sorry
def dR : Expr := sorry

/-- 오른쪽 세 겹에서 한 겹 안쪽의 쌍. -/
def ctxI : Ctx := sorry
def dI : Expr := sorry

theorem ex2b : pairs3 = plug ctxL (.trans (.trans dL)) ∧ pairs3 = plug ctxR (.trans (.trans dR)) ∧
    pairs3 = plug ctxI (.trans (.trans dI)) := sorry

/-- 오른쪽의 두 위치는 같은 식을 낸다. 한 걸음 뒤의 식은 모두 몇 가지인가? -/
theorem ex2b_same : plug ctxR dR = plug ctxI dI := sorry

theorem ex2b_differ : plug ctxL dL ≠ plug ctxR dR := sorry

/-- (2c) 힌트: `intro h`로 가정을 받는다(`v`는 이미 정리의 인자다). 첫 `cases h`는 왼쪽 변의 뿌리가 덧셈이어서
`pair`를 배제하고 `inL`·`inR`만 남긴다. 안쪽에서 한 번 더 `cases`하면 `T(x)`나 `T(y)`의 자식이 변수여서 `pair`가 배제된다. -/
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

/-- (3b) 원래 식은 오류를 내는데 `dupLeft` 결과는 성공하는 `y`. `y` 자체는 평가에 성공한다. 오류는 두 값을 받은 덧셈의 모양 검사에서 나온다. -/
def badShapeY : Matrix := sorry

theorem ex3b : errorDisappears (trial badShapeY) = true := sorry

/-! ## 문항 4　대칭과 비대칭

(4a) 전치를 전부 지우는 `badDrop`을 `x`에 적용한 결과가 `T(x)`와 같아 보이는 정사각행렬 `blindM`과,
원소에서 갈라지는 정사각행렬 `sharpM`을 고른다.
(4b) §3.7의 셋째 진술을 다른 입력에서 재현한다. `x = xs`, `y = ys`일 때 `T(x)+T(y)`와 `T(x+y)`가 서로 다른
모양 쌍으로 실패하도록 `xs`, `ys`를 고른다. 두 모양이 모두 정사각형이면 안 된다. 이유를 본문 §3.7에서 찾아 적어 보자.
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
