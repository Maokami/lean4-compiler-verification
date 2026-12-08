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
def ex1aAnswer : Expr := .var "x"

theorem ex1a : opt four = ex1aAnswer := by rfl

/-! **해설 1.** `opt`는 안쪽부터 접는다. `T(x)`에서 `cancelPair x = T(x)`, 그 위에서 `cancelPair (T x) = x`,
다시 `T(x)`, 마지막에 `x`다. 네 겹은 두 쌍이므로 둘 다 사라지고 `x`가 남는다. 규칙의 열로는 뿌리에서
`Pair`를 두 번 쓴다. 첫 걸음은 `d = T(T(x))`로 `T(T(T(T x)))`를 `T(T x)`로, 둘째 걸음은 `d = x`다. -/

/-- (1b) `four`에서 `x`까지 가는 규칙의 열을 쓴다. 규칙을 두 번 쓴다. -/
theorem ex1b : Steps four (.var "x") :=
  .step (.pair _) (.step (.pair _) (.refl _))

/-- (1c) `mixed`에는 지울 쌍이 없다. 그것을 `NoPair`로 확인하고 `opt mixed = mixed`를 보인다. -/
theorem ex1c : NoPair mixed :=
  ⟨⟨True.intro, True.intro⟩, True.intro, True.intro⟩

theorem ex1d : opt mixed = mixed := by rfl

/-! **해설 1c·1d.** `T(x) + T(⟨B⟩)`의 두 전치는 각각 잎 `x`와 `⟨B⟩`에 한 겹씩만 붙어 있다.
`NoPair`의 전치 절은 "자식이 전치로 시작하지 않는다"인데 두 자식은 변수와 리터럴이다. 따라서 `cancelPair`가
두 번 모두 `T`를 되붙여 `opt mixed = mixed`이다. `T(x)+T(y)`처럼 전치가 낱개로 흩어진 식은 이 장의 규칙으로 줄지 않는다. -/

/-! ## 문항 2　문맥으로 읽기

§3.2는 규칙 유도를 문맥 `C`와 식 `d`의 쌍으로 읽는다. 본문의 예와 다른 두 식에서 직접 쌍을 구한다.
(2a) `T(⟨B⟩ + T(T(x)))`에서 지우는 쌍은 덧셈의 오른쪽 피연산자 안에 있고, 그 덧셈 전체가 전치 한 겹 아래에 있다.
문맥 `ctxN`과 식 `dN`을 정하고 같은 판단의 유도 항도 쓴다.
(2b) `T(T(y)) + T(T(T(x)))`에는 규칙을 적용할 위치가 셋이다. 위치마다 문맥과 식의 쌍(`ctxL, dL`, `ctxR, dR`, `ctxI, dI`)을 쓰고,
한 걸음 뒤의 식이 몇 가지인지 센다.
(2c) `T(x) + T(y)`는 어떤 식으로도 더 고칠 수 없다. 이를 역전 규칙으로 보인다.
-/

def nested : Expr := .trans (.add (.lit B) (.trans (.trans (.var "x"))))

def ctxN : Ctx := .trans (.addR (.lit B) .hole)
def dN : Expr := .var "x"

theorem ex2a : nested = plug ctxN (.trans (.trans dN)) ∧
    Expr.trans (.add (.lit B) (.var "x")) = plug ctxN dN := ⟨rfl, rfl⟩

theorem ex2a_rewrites : Rewrites nested (.trans (.add (.lit B) (.var "x"))) := .inT (.inR _ (.pair _))

def pairs3 : Expr := .add (.trans (.trans (.var "y"))) (.trans (.trans (.trans (.var "x"))))

/-- 왼쪽 피연산자의 쌍. -/
def ctxL : Ctx := .addL .hole (.trans (.trans (.trans (.var "x"))))
def dL : Expr := .var "y"

/-- 오른쪽 세 겹에서 뿌리의 쌍. -/
def ctxR : Ctx := .addR (.trans (.trans (.var "y"))) .hole
def dR : Expr := .trans (.var "x")

/-- 오른쪽 세 겹에서 한 겹 안쪽의 쌍. -/
def ctxI : Ctx := .addR (.trans (.trans (.var "y"))) (.trans .hole)
def dI : Expr := .var "x"

theorem ex2b : pairs3 = plug ctxL (.trans (.trans dL)) ∧ pairs3 = plug ctxR (.trans (.trans dR)) ∧
    pairs3 = plug ctxI (.trans (.trans dI)) := ⟨rfl, rfl, rfl⟩

/-- 오른쪽의 두 위치는 같은 식을 낸다. 한 걸음 뒤의 식은 모두 몇 가지인가? -/
theorem ex2b_same : plug ctxR dR = plug ctxI dI := rfl

theorem ex2b_differ : plug ctxL dL ≠ plug ctxR dR := by
  intro h
  cases h

/-- (2c) 힌트: `intro h`로 가정을 받는다(`v`는 이미 정리의 인자다). 첫 `cases h`는 왼쪽 변의 뿌리가 덧셈이어서
`pair`를 배제하고 `inL`·`inR`만 남긴다. 안쪽에서 한 번 더 `cases`하면 `T(x)`나 `T(y)`의 자식이 변수여서 `pair`가 배제된다. -/
theorem ex2c (v : Expr) :
    ¬ Rewrites (.add (.trans (.var "x")) (.trans (.var "y"))) v := by
  intro h
  cases h with
  | inL _ h' =>
    cases h' with
    | inT h'' => exact leaf_stuck _ _ h''
  | inR _ h' =>
    cases h' with
    | inT h'' => exact leaf_stuck _ _ h''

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
def sameShapeY : Matrix := B

theorem ex3a : valuesDiffer (trial sameShapeY) = true := by decide

/-- (3b) 원래 식은 오류를 내는데 `dupLeft` 결과는 성공하는 `y`. `y` 자체는 평가에 성공한다. 오류는 두 값을 받은 덧셈의 모양 검사에서 나온다. -/
def badShapeY : Matrix := D

theorem ex3b : errorDisappears (trial badShapeY) = true := by decide

/-! ## 문항 4　대칭과 비대칭

(4a) 전치를 전부 지우는 `badDrop`을 `x`에 적용한 결과가 `T(x)`와 같아 보이는 정사각행렬 `blindM`과,
원소에서 갈라지는 정사각행렬 `sharpM`을 고른다.
(4b) §3.7의 셋째 진술을 다른 입력에서 재현한다. `x = xs`, `y = ys`일 때 `T(x)+T(y)`와 `T(x+y)`가 서로 다른
모양 쌍으로 실패하도록 `xs`, `ys`를 고른다. 두 모양이 모두 정사각형이면 안 된다. 이유를 본문 §3.7에서 찾아 적어 보자.
-/

def blindM : Matrix := ⟨2, 2, fun i j => Int.ofNat (i.val + j.val)⟩
def sharpM : Matrix := ⟨2, 2, fun i j => Int.ofNat (2 * i.val + j.val)⟩

theorem ex4a_blind :
    observe (inputs blindM blindM) (badDrop (.var "x")) =
      observe (inputs blindM blindM) (.trans (.var "x")) := by decide

theorem ex4a_sharp :
    observe (inputs sharpM sharpM) (badDrop (.var "x")) ≠
      observe (inputs sharpM sharpM) (.trans (.var "x")) := by decide

def xs : Matrix := B
def ys : Matrix := D

theorem ex4b :
    observe (inputs xs ys) distLeft ≠ observe (inputs xs ys) distRight := by decide

/-! ## 풀이 해설

**1a·1b.** `opt`는 안쪽부터 접는다. `cancelPair x = T(x)`, `cancelPair (T x) = x`, 다시 `T(x)`, 마지막에 `x`다.
두 쌍이 모두 사라진다. 규칙의 열은 첫 걸음에서 `d = T(T(x))`로 네 겹을 두 겹으로, 둘째 걸음에서 `d = x`로 줄인다.
**1c·1d.** `T(x) + T(⟨B⟩)`의 두 전치는 변수와 리터럴에 한 겹씩만 붙어 있어 `NoPair`이고 `opt`가 `T`를 되붙인다.

**2a.** `T(⟨B⟩ + T(T(x)))`의 구멍은 덧셈의 오른쪽 안이고, 그 위에 `T`가 한 겹 있다. `C = T(⟨B⟩ + □)`, `d = x`다.
유도 항은 `.inT (.inR _ (.pair _))`로, 문맥을 바깥에서 안으로 읽은 순서(`T`, 덧셈의 오른쪽, 구멍)와 규칙을 안에서 바깥으로 쌓은 순서가 거울이다.
**2b.** 위치는 셋이다. 왼쪽의 쌍은 `C = □ + T(T(T(x)))`, `d = y`다. 오른쪽 세 겹에서 뿌리의 쌍은 `C = T(T(y)) + □`, `d = T(x)`,
한 겹 안쪽의 쌍은 `C = T(T(y)) + T(□)`, `d = x`다. 뒤의 둘은 한 걸음 뒤에 같은 식 `T(T(y)) + T(x)`를 내고(`ex2b_same`),
왼쪽 쌍은 다른 식 `y + T(T(T(x)))`를 낸다. 한 걸음 뒤의 식은 모두 2가지다. 위치는 3곳이지만 결과는 2가지라는 점이 §3.2의 ‘유도’와 ‘결과’의 구별이다.
**2c.** 첫 `cases h`는 왼쪽 변의 뿌리가 덧셈이어서 `pair`를 배제하고 `inL`·`inR`만 남긴다. 둘째 `cases`에서는 `T(x)`나 `T(y)`의 자식이
변수여서 `pair`가 배제되고, 남은 `inT`가 요구하는 `x ⟶ _`는 잎에서 성립하지 않는다(`leaf_stuck`).

**3a.** `y = B`이면 원래 식은 `A + B`(원소 `[[-1,0,1],[2,3,4]]`), `dupLeft`는 `A + A`(`[[-4,-2,0],[2,4,6]]`)다.
둘 다 2×3 성공이고 원소만 다르다. **3b.** `y = D`이면 `x`와 `y`는 모두 성공해 `A`(2×3)와 `D`(3×1)를 낸다. 원래 식의 오류는
두 값을 받은 부모 덧셈의 모양 검사에서 나와 `mismatch (2,3) (3,1)`이다. `dupLeft`는 부모의 오른쪽 자리에 `A`를 넣어 `A + A`를 만들므로
이 검사가 통과한다. 결함이 가린 것은 ‘오른쪽 식의 오류’가 아니라 두 피연산자의 모양 불일치다.

**4a.** 대칭행렬 `[[0,1],[1,2]]`에서는 `badDrop x`와 `T(x)`가 같다. 비대칭 `[[0,1],[2,3]]`에서는 `T(x) = [[0,2],[1,3]]`이어서 원소가 갈라진다.
모양 2×2만 비교하면 이 결함은 들키지 않는다. **4b.** `xs = B`(2×3), `ys = D`(3×1)이면 `T(x)+T(y)`는 `mismatch (3,2) (1,3)`,
`T(x+y)`는 `mismatch (2,3) (3,1)`이다. 두 식은 피연산자의 좌우 순서를 유지한 채 각 모양의 행과 열만 서로 바뀐다.
두 입력이 모두 정사각형이면 `(r,r)`과 `(s,s)`는 행·열을 바꿔도 같아 두 식이 같은 오류를 낸다(예: 2×2와 3×3에서 둘 다 `mismatch (2,2) (3,3)`).
-/

end Redesign03
