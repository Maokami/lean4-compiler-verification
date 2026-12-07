-- English SHA-256: 6149dc950dd3a38fdd69bc5b859d03ea788b8cb01c715abb525456a3d4df4301
-- Terminology SHA-256: e5bb4db2c62ef680d16d4a5377d27835977b8f64f93badadcae03137fb21ed29
import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Translations.Ch02

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "구조적 귀납" =>
%%%
tag := "ch03"
file := "chapter-03"
%%%

2장에서 Toy JAX의 소스 언어를 만들었다. `Expr` 나무와 환경, 그리고 경우를 나누어 정의하며 행렬이나 모양 오류를 돌려주는 `eval`이다. 거기서는 입력을 바꿔 같은 식의 실행 결과를 비교했다. 실행 한 번은 환경 하나만 다룬다. 하지만 최적화기나 컴파일러는 받은 나무를 모두 변환하므로, 그 정확성은 모든 식과 환경에 대해 말해야 한다.

이 장에서는 첫 번째 변환과 그 증명 기법을 더한다. `rebuild`는 실행 전에 식을 재귀적으로 재조립한다. 먼저 잘못된 후보 `duplicateAtRoot`를 드러내는 입력을 고른다. 그런 다음 구조적 귀납으로 `eval_rebuild`를 증명한다. 재귀 자식마다 귀납 가설을 받고, 그 가설로 해당 결과를 재작성한다. 4장에서는 재작성이 나무 자체를 바꾼 뒤에 같은 추론을 쓴다.

*목표.* 이 장을 마치면 다음을 할 수 있다.

* 올바른 변환과 잘못된 변환을 구별하는 입력을 고른다. 한 번은 원소로, 한 번은 모양 오류로 구별한다 (C03-PROBE).
* `eval_rebuild`에서처럼 `Expr`의 각 생성자에서 증명이 어떤 귀납 가설을 받고 각 가설이 어디를 재작성하는지 말한다.
* 귀납과 1장의 `transpose_twice`를 함께 써서 변환이 모든 식과 환경에서 평가 결과를 보존함을 증명한다 (C03-WRAP).
* 다른 재귀 타입 `Mobile`의 성질을 구조적 귀납으로 증명한다 (C03-WORKSHOP).

```lean -show
namespace Chapter03

open Chapter01 (Matrix sample column transpose transpose_twice)
open Chapter02 (Expr Env eval inputs observe Observation)
```

# 결함을 드러내는 입력 고르기
%%%
tag := "ch03-s1"
%%%

2장의 `Expr`, `Env`, `eval`을 그대로 쓴다. `rebuild`는 두 종류의 잎을 그대로 돌려준다. 전치에서는 자식 하나, 덧셈에서는 양쪽 자식을 원래 자리에 재조립한다.

```lean
def rebuild : Expr → Expr
  | .lit m => .lit m
  | .var name => .var name
  | .trans e => .trans (rebuild e)
  | .add l r => .add (rebuild l) (rebuild r)

def sampleTree : Expr := .add (.trans (.var "x")) (.var "y")

def duplicateAtRoot : Expr → Expr
  | .add l _ => .add (rebuild l) (rebuild l)
  | e => rebuild e
```

`sampleTree`는 `transpose x + y`다. 다른 후보 `duplicateAtRoot`는 뿌리 덧셈의 오른쪽에 재조립한 왼쪽을 한 번 더 넣는다. x에 1장의 `sample`을 넣으면 전치 결과는 3×2의 \[\[−2, 1\], \[−1, 2\], \[0, 3\]\]이다. y도 같은 값일 때 두 후보 모두 \[\[−4, 2\], \[−2, 4\], \[0, 6\]\]을 반환한다.

*실행하기 전에* x를 그대로 두고 y만 바꿔 보자. 첫 입력은 두 후보 모두 성공하되 원소가 달라야 한다. 둘째에서는 올바른 후보가 모양 불일치로 실패하고 왼쪽을 복제한 후보는 성공해야 한다. 두 경우에서 각각 어느 모양과 원소 또는 오류가 나올지 적는다.

::::disclosure
예측 뒤 열기 · 세 환경 검산

```
lake build Chapter03
lake env lean Chapter03/Start.lean
```

```lean
def compareCandidates (y : Matrix) :=
  let ρ := inputs sample y
  (observe ρ (rebuild sampleTree), observe ρ (duplicateAtRoot sampleTree))
```

```lean (name := runCandidates)
#eval compareCandidates (transpose sample)
#eval compareCandidates ⟨3, 2, fun _ _ => 1⟩
#eval compareCandidates column
```

```leanOutput runCandidates
(Chapter02.Observation.ok ((3, 2), [[-4, 2], [-2, 4], [0, 6]]),
 Chapter02.Observation.ok ((3, 2), [[-4, 2], [-2, 4], [0, 6]]))
```

```leanOutput runCandidates
(Chapter02.Observation.ok ((3, 2), [[-1, 2], [0, 3], [1, 4]]),
 Chapter02.Observation.ok ((3, 2), [[-4, 2], [-2, 4], [0, 6]]))
```

```leanOutput runCandidates
(Chapter02.Observation.error (Chapter02.EvalError.shapeMismatch (3, 2) (3, 1)),
 Chapter02.Observation.ok ((3, 2), [[-4, 2], [-2, 4], [0, 6]]))
```

출력 쌍은 매번 올바른 재조립, 왼쪽 복제 순서다. y를 3×2의 1로 채우면 올바른 결과는 \[\[−1, 2\], \[0, 3\], \[1, 4\]\]이고 복제 결과는 그대로다. y를 3×1의 `column`으로 바꾸면 재조립은 `shapeMismatch (3, 2) (3, 1)`을 내고 복제는 여전히 3×2를 반환한다.
::::

## C03-PROBE · 나만의 구별 입력 두 개
%%%
tag := "C03-PROBE"
%%%

같은 모양에서 원소가 달라지는 `sameShapeY`와, 복제 후보가 놓치는 모양 오류를 드러내는 `badShapeY`를 직접 만든다. `sameShapePrediction`과 `badShapePrediction`에 각각 (재조립 결과, 복제 결과)를 기록한다. 요구한 대로 두 후보를 구별하기만 하면 검사기는 어떤 크기와 원소든 받아들인다.

```
lake build Chapter03
cp -n exercises/03/C03-PROBE.lean MyC03Probe.lean
python3 check_exercise.py C03-PROBE MyC03Probe.lean
```

PowerShell에서는 복사 줄을 `Copy-Item 원본 사본`으로 바꾸고 새 대상 이름을 고른다. 고친 사본을 다시 검사해 문제 ID와 함께 `PASS`가 나오는지 확인한다. [풀이](chapter-03/index.html#sol-C03-PROBE)

:::disclosure
힌트 1 · 값만 바꾸기

왼쪽과 같은 모양에서, 왼쪽과 다른 원소를 하나 정한다.
:::

:::disclosure
힌트 2 · 모양이 맞지 않게 하기

y의 행 수나 열 수를 바꾼다. 두 후보 중 어느 쪽이 y를 실제 피연산자로 쓰는지 짚는다.
:::

# 재귀 호출에서 귀납 가설 고르기
%%%
tag := "ch03-s2"
%%%

목표는 임의의 환경 `ρ`와 식 `e`에 대해 `eval ρ (rebuild e) = eval ρ e`를 보이는 것이다. 성공이면 같은 행렬이므로 모양과 모든 원소가 같고, 실패이면 같은 오류와 두 피연산자 모양이 남는다. 각 재귀 호출은 같은 환경을 쓰므로 `ρ`를 고정하고 식의 생성자로 나눈다.

종이에 `transpose x + y`를 그리고 재귀 호출이 생기는 자리를 표시하자. 전치의 자식이 x일 때 어느 등식을 받아야 전치 결과가 같은가? 뿌리 덧셈에서 왼쪽 전치의 등식을 이미 썼다면, 오른쪽의 어떤 등식이 남는가? 부모 전체에 대한 등식은 지금 증명하고 있는 목표다.

:::table +header
*
  * 현재 마디
  * 귀납 가설로 받는 등식
  * 등식을 쓸 자리
*
  * 리터럴 또는 입력
  * 없음
  * 잎의 정의가 계산된다.
*
  * 전치 child
  * `eval ρ (rebuild child) = eval ρ child`
  * 전치에 넘길 자식 결과
*
  * 덧셈 left right
  *
    `eval ρ (rebuild left) = eval ρ left`

    `eval ρ (rebuild right) = eval ρ right`
  *
    왼쪽을 얻는 계산

    오른쪽을 얻는 계산
:::

Lean에서 잎은 `rfl`로 닫는다. 재귀 경우의 `simp only [rebuild, eval]`은 현재 생성자에서 함수 식을 한 단계 펼친다. 전치는 자식 결과를 한 번 재작성한다. 덧셈의 첫 재작성은 왼쪽 결과만 원래 값으로 돌려놓으므로, 오른쪽 결과에 둘째 가설을 써야 한다. 두 등식은 `.ok`와 `.error`를 모두 포함한다. 왼쪽 오류가 있으면 평가기는 원래와 같은 오류를 반환하고, 왼쪽이 성공하면 오른쪽 결과까지 일치한다.

```lean
theorem eval_rebuild (ρ : Env) (e : Expr) : eval ρ (rebuild e) = eval ρ e := by
  induction e with
  | lit m => rfl
  | var name => rfl
  | trans child ih =>
    simp only [rebuild, eval]
    rw [ih]
  | add left right ihLeft ihRight =>
    simp only [rebuild, eval]
    rw [ihLeft, ihRight]
```

## C03-WRAP · 변수 잎에 전치 두 개 넣기
%%%
tag := "C03-WRAP"
%%%

```lean
def wrapVariables : Expr → Expr
  | .lit m => .lit m
  | .var name => .trans (.trans (.var name))
  | .trans e => .trans (wrapVariables e)
  | .add l r => .add (wrapVariables l) (wrapVariables r)
```

`wrapVariables`는 모든 변수 잎을 전치 두 개로 감싼다. 먼저 `transpose x + y`에서 변환 뒤의 나무를 그린다. 성공과 모양 오류가 나오는 환경을 하나씩 떠올리고 결과를 예측한다. 이제 임의의 환경과 식에서 평가 결과가 같다는 `eval_wrap`을 사본에서 증명한다.

```
lake build Chapter01 Chapter03
cp -n exercises/03/C03-WRAP.lean MyC03Wrap.lean
python3 check_exercise.py C03-WRAP MyC03Wrap.lean
```

[풀이](chapter-03/index.html#sol-C03-WRAP)

:::disclosure
힌트 1 · 변환이 바꾸는 잎

어떤 잎에서 조회한 행렬에 두 전치가 적용되는가?
:::

:::disclosure
힌트 2 · 이미 증명한 등식

1장의 transpose\_twice를 조회 결과에 적용해 .ok 안의 행렬을 바꾼다.
:::

:::disclosure
힌트 3 · 재귀 호출을 하나씩 짚기

전치의 자식과 덧셈의 두 자식 각각에 평가 등식을 적고, 재작성할 자리를 찾는다.
:::

## C03-WORKSHOP · 모빌 두 번 뒤집기
%%%
tag := "C03-WORKSHOP"
%%%

```lean -show
namespace Workshop
```

```lean
inductive Mobile where
  | weight (mass : Nat)
  | fork (left right : Mobile)

def mirror : Mobile → Mobile
  | .weight n => .weight n
  | .fork l r => .fork (mirror r) (mirror l)

abbrev MirrorInvolution :=
  ∀ (m : Mobile), mirror (mirror m) = m

example : mirror (.fork (.weight 1) (.fork (.weight 2) (.weight 3))) =
    .fork (.fork (.weight 3) (.weight 2)) (.weight 1) := rfl
```

```lean -show
end Workshop

open Chapter03.Workshop (Mobile mirror)
```

모빌은 추 하나이거나 두 모빌을 매단 쌍이다. 주어진 Mobile과 mirror 정의를 그대로 두고 mirrorMirror의 증명만 편집하자. 두 번 뒤집으면 모든 모빌이 복원됨을 증명하자. 쌍인 경우 두 가설이 각각 어느 자식에 관한 것인지 표시하자.

첫 목표에서 `rfl`을 시도하자. m의 생성자를 모르는 상태에서는 `mirror (mirror m)`의 계산이 멈춘다. 증명에서 어떤 생성자를 다뤄야 하는가?

이전 버전의 풀이가 있다면 새 시작 파일을 다른 이름으로 복사하고 `:= by` 뒤의 증명만 옮기자. 위 정의는 `Chapter03.Workshop`에서 가져온다.

```
cp -n exercises/03/C03-WORKSHOP.lean My03Workshop.lean
python3 check_exercise.py C03-WORKSHOP My03Workshop.lean
```

첫 검사에서 `unsolved goals`와 `⊢` 오른쪽의 목표를 읽자. [풀이](chapter-03/index.html#sol-C03-WORKSHOP)

:::disclosure
힌트 1 · 모빌의 구조로 나누기

모빌의 재귀 구조에 따라 귀납하자.
:::

:::disclosure
힌트 2 · fork 갈래 펼치기

fork 갈래에서 mirror를 두 번 펼친 뒤 두 자식에 대한 가설로 치환하자.
:::

# 다음 장으로
%%%
tag := "ch03-s3"
%%%

`rebuild`는 모든 마디를 제자리에 되돌려 놓으므로 아무것도 최적화하지 않는다. 4장에서는 나무를 실제로 바꾸는 최적화 재작성을 더한다. 연속한 두 전치를 함께 제거하는 규칙이다. 새 나무가 같은 행렬이나 같은 모양 오류를 돌려준다는 것은 같은 귀납으로 증명하고, 의도한 마디가 사라졌는지는 별도의 구조 검사로 확인한다.

# 풀이
%%%
tag := "ch03-solutions"
number := false
%%%

## C03-PROBE
%%%
tag := "sol-C03-PROBE"
%%%

y가 3×2 영행렬이면 재조립의 값은 왼쪽 전치의 값과 같고, 복제는 그 값을 두 배로 만든다. y가 2×2라면 재조립만 `shapeMismatch (3, 2) (2, 2)`를 돌려준다.

```lean -keep
def sameShapeY : Matrix := ⟨3, 2, fun _ _ => 0⟩
def badShapeY : Matrix := ⟨2, 2, fun _ _ => 0⟩

def sameShapePrediction : Observation × Observation :=
  (.ok ((3, 2), [[-2, 1], [-1, 2], [0, 3]]),
   .ok ((3, 2), [[-4, 2], [-2, 4], [0, 6]]))

def badShapePrediction : Observation × Observation :=
  (.error (.shapeMismatch (3, 2) (2, 2)),
   .ok ((3, 2), [[-4, 2], [-2, 4], [0, 6]]))
```

## C03-WRAP
%%%
tag := "sol-C03-WRAP"
%%%

변수 경우에는 환경에서 얻은 행렬에 1장의 `transpose_twice`를 적용한다. 이미 있는 전치에서는 자식의 귀납 가설이 필요하고, 덧셈에서는 왼쪽과 오른쪽 가설을 각각 쓴다. 리터럴은 변환이 그대로 보존한다.

```lean -keep
theorem eval_wrap (ρ : Env) (e : Expr) : eval ρ (wrapVariables e) = eval ρ e := by
  induction e with
  | lit m => rfl
  | var name =>
    change Except.ok (transpose (transpose (ρ name))) = Except.ok (ρ name)
    rw [transpose_twice]
  | trans child ih =>
    simp only [wrapVariables, eval]
    rw [ih]
  | add left right ihLeft ihRight =>
    simp only [wrapVariables, eval]
    rw [ihLeft, ihRight]
```

## C03-WORKSHOP
%%%
tag := "sol-C03-WORKSHOP"
%%%

m에 대한 귀납으로 `rfl`이 닫는 weight 경우와, mirror를 펼친 뒤 두 가설로 마무리하는 fork 경우를 나눈다.

```lean -keep
theorem mirrorMirror (m : Mobile) : mirror (mirror m) = m := by
  induction m with
  | weight n => rfl
  | fork l r hl hr => simp [mirror, hl, hr]
```

```lean -show
end Chapter03
```
