-- English SHA-256: 98a41a3a65a5c2d310f7ca4b3158e66dd5bce576578dbb14a25fc59f01d77f40
-- Terminology SHA-256: da4f88062fc519f5ab91366e05c1a7b0fd560c34477f6e81e7459c6721cbe8b7
import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Translations.Ch01
import ToyJaxBook.Translations.Ch02

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "의미를 보존하는 재작성" =>
%%%
tag := "ch04"
file := "chapter-04"
%%%

3장에서는 나무를 재조립해도 모든 식과 환경에서 평가 결과가 같음을 구조적 귀납으로 증명했다. 그 변환은 모든 마디를 제자리에 되돌려 놓으므로 일을 줄이지 않는다. 최적화기는 마디를 제거하고, 잘못된 마디를 제거하면 나오는 행렬이 달라진다.

이 장에서는 Toy JAX의 최적화기를 더한다. 연속한 두 전치를 없애는 재작성이다. 순회 함수 `walk`는 전치마다 국소 규칙 `cancelPair`를 적용한다. 1장의 `transpose_twice`가 국소 규칙을 정당화하고, 3장의 귀납이 이를 `fold_value`로 넓힌다. 접은 나무는 모든 식과 환경에서 같은 행렬이나 같은 모양 오류를 돌려준다. 평가 결과가 보존된다는 사실만으로는 무엇이 제거되었는지 알 수 없으므로, `pair_shape` 같은 구조 검사로 결과 나무를 따로 확인한다. 6장에서는 `fold_value`를 다시 쓴다.

*목표.* 이 장을 마치면 다음을 할 수 있다.

* 전치 하나를 지우는 재작성을 드러내는 입력을 찾는다. 직사각형에서는 모양이, 비대칭 정사각형에서는 원소가 달라진다.
* 재작성의 정확성을 한 마디에 대한 국소 법칙으로 쓰고, `fold_value`처럼 `walk_value`로 모든 식에 넓힌다.
* 리터럴의 전치도 접도록 최적화기를 확장하고, 새 나무의 구조를 확인하고, 평가 결과가 보존됨을 증명한다 (C04-LITERAL).
* 값만 검사하면 아무것도 제거하지 않는 규칙도 통과하는 이유를 설명하고, 구조에 관한 사실을 별도의 명제로 증명한다 (C04-WORKSHOP).

```lean -show
namespace Chapter04

open Chapter01 (Matrix sample column transpose transpose_twice)
open Chapter02 (Expr Env eval inputs observe)
```

# 전치 하나를 지우면 언제 드러날까?
%%%
tag := "ch04-s1"
%%%

2장의 식과 평가기를 이어 쓴다. `walk combine`은 잎을 그대로 두고, 덧셈에서는 양쪽을 원래 순서로 방문한다. 전치에서는 자식을 먼저 변환한 뒤 바깥 전치 자리에 무엇을 돌려줄지 `combine`이 정한다. 잘못된 `badDrop`은 받은 자식을 그대로 돌려주므로 전치 마디를 모두 지운다.

```lean
def walk (combine : Expr → Expr) : Expr → Expr
  | .lit m => .lit m
  | .var name => .var name
  | .trans e => combine (walk combine e)
  | .add l r => .add (walk combine l) (walk combine r)

def badDrop (child : Expr) : Expr := child

def probe : Expr := .trans (.var "x")

def symmetric : Matrix :=
  ⟨2, 2, fun i j => Int.ofNat (i.val + j.val)⟩

def asymmetric : Matrix :=
  ⟨2, 2, fun i j => Int.ofNat (2 * i.val + j.val)⟩
```

`probe`는 `transpose x`다. 대칭 2×2에서는 원본과 `badDrop` 결과가 같을 수 있다. x를 직사각형인 `sample`로 바꾸면 어느 축에서 차이가 나는가? 비대칭 정사각형에서는 두 결과의 모양과 원소 (0, 1)을 각각 예측한다.

::::disclosure
예측 뒤 열기 · 전치 하나를 지운 결과

```
lake build Chapter04
lake env lean Chapter04/Start.lean
```

```lean
def trial (m : Matrix) :=
  let ρ := inputs m m
  (observe ρ probe, observe ρ (walk badDrop probe))
```

```lean (name := tryBad)
#eval trial symmetric
#eval trial sample
#eval trial asymmetric
```

```leanOutput tryBad
(Chapter02.Observation.ok ((2, 2), [[0, 1], [1, 2]]), Chapter02.Observation.ok ((2, 2), [[0, 1], [1, 2]]))
```

```leanOutput tryBad
(Chapter02.Observation.ok ((3, 2), [[-2, 1], [-1, 2], [0, 3]]),
 Chapter02.Observation.ok ((2, 3), [[-2, -1, 0], [1, 2, 3]]))
```

```leanOutput tryBad
(Chapter02.Observation.ok ((2, 2), [[0, 2], [1, 3]]), Chapter02.Observation.ok ((2, 2), [[0, 1], [2, 3]]))
```

각 쌍은 원본, 전치를 지운 결과 순서다. 대칭 2×2에서는 둘 다 \[\[0, 1\], \[1, 2\]\]다. 직사각형에서는 원본이 3×2, 지운 결과가 2×3이다. 비대칭 2×2에서는 모양이 같지만 원본의 (0, 1)은 2, 지운 결과의 (0, 1)은 1이다.
::::

# 연속한 두 마디만 지우기
%%%
tag := "ch04-s2"
%%%

바깥 전치를 하나 처리한다고 하자. 자식을 먼저 접은 결과가 `.trans inner`이면 바깥 전치와 안쪽 전치를 함께 없애고 `inner`를 남긴다. 그렇지 않으면 바깥 전치를 그대로 붙인다. `walk`가 덧셈의 두 가지를 따로 방문하므로 서로 다른 가지의 전치는 짝을 이루지 않는다.

```lean
def cancelPair : Expr → Expr
  | .trans inner => inner
  | child => .trans child

def nested : Expr :=
  .add (.trans probe) (.trans (.trans (.var "y")))
```

먼저 식의 구조를 예측하자. `transpose x`와 `transpose (transpose x)`가 각각 어느 생성자로 시작해야 할까? `nested`에는 덧셈 양쪽에 붙어 있는 이중 전치가 각각 하나씩 있다. 두 가지가 모두 방문되면 어떤 덧셈이 남을까?

```lean
theorem single_shape : walk cancelPair probe = probe := by
  rfl

theorem pair_shape : walk cancelPair (.trans probe) = .var "x" := by
  rfl

theorem nested_shape : walk cancelPair nested = .add (.var "x") (.var "y") := by
  rfl
```

세 등식은 평가 결과가 아니라 AST를 비교한다. 전치를 그대로 다시 붙이는 항등 후보는 평가 결과가 맞아도 두 전치를 없애야 하는 구조 검사에 실패한다. 반대로 모든 전치를 지우는 후보는 이중 전치 입력 하나에서 맞더라도 단일 전치를 남겨야 하는 검사를 통과하지 못한다.

# 국소 법칙을 모든 식으로 넓히기
%%%
tag := "ch04-s3"
%%%

국소 법칙은 접은 식을 평가한 결과가, 자식을 평가하고 성공한 행렬에만 전치를 적용한 결과와 같다고 말한다. 여기서 `Except.map`은 `.ok` 안의 행렬에 함수를 적용하고 `.error`의 오류를 그대로 남긴다.

```lean
theorem cancelPair_value (ρ : Env) (child : Expr) :
    eval ρ (cancelPair child) = (eval ρ child).map transpose := by
  cases child with
  | lit m => rfl
  | var name => rfl
  | add l r => rfl
  | trans inner =>
    simp only [cancelPair, eval]
    cases eval ρ inner with
    | error reason => rfl
    | ok m =>
      change Except.ok m = Except.ok (transpose (transpose m))
      rw [transpose_twice]
```

자식이 전치라면 `inner`의 평가 결과를 두 경우로 나눈다. 실패하면 전치 전후에 같은 오류가 남는다. 성공하면 1장의 `transpose_twice`로 같은 모양과 같은 원소의 행렬임을 보인다. 자식이 전치가 아닌 경우에는 바깥 전치가 남으므로 정의로 등식이 성립한다.

```lean
theorem walk_value {ρ : Env} (combine : Expr → Expr)
    (localLaw : ∀ child, eval ρ (combine child) = (eval ρ child).map transpose)
    (e : Expr) : eval ρ (walk combine e) = eval ρ e := by
  induction e with
  | lit m => rfl
  | var name => rfl
  | trans child ih =>
    change eval ρ (combine (walk combine child)) = (eval ρ child).map transpose
    rw [localLaw, ih]
  | add l r ihL ihR =>
    simp only [walk, eval]
    rw [ihL, ihR]

theorem fold_value (ρ : Env) (e : Expr) :
    eval ρ (walk cancelPair e) = eval ρ e :=
  walk_value cancelPair (cancelPair_value ρ) e
```

전체 정리에서는 3장과 같이 식의 구조에 귀납한다. 전치에서는 국소 법칙으로 `combine`을 통과한 결과를 바꾼 다음 자식의 귀납 가설을 적용한다. 덧셈에서는 좌우 가설을 각각 써서 접기 전과 동일한 순서로 동일한 값을 더하거나 동일한 오류를 돌려준다. `fold_value`는 이 증명을 우리 규칙에 적용해 모든 식과 환경에 대한 결론을 얻는다.

```lean (name := tryFold)
#eval [observe (inputs sample sample) nested,
       observe (inputs sample sample) (walk cancelPair nested)]
#eval [observe (inputs sample column) nested,
       observe (inputs sample column) (walk cancelPair nested)]
```

```leanOutput tryFold
[Chapter02.Observation.ok ((2, 3), [[-4, -2, 0], [2, 4, 6]]),
 Chapter02.Observation.ok ((2, 3), [[-4, -2, 0], [2, 4, 6]])]
```

```leanOutput tryFold
[Chapter02.Observation.error (Chapter02.EvalError.shapeMismatch (2, 3) (3, 1)),
 Chapter02.Observation.error (Chapter02.EvalError.shapeMismatch (2, 3) (3, 1))]
```

`nested`에서 x와 y가 모두 2×3 `sample`이면, 접기 전후가 모두 2×3의 \[\[−4, −2, 0\], \[2, 4, 6\]\]을 반환한다. y만 3×1로 바꾸면 양쪽 모두 `shapeMismatch (2, 3) (3, 1)`을 낸다. 위 구조 정리는 환경과 상관없이 나무가 어떻게 바뀌는지 확인한다.

## C04-LITERAL · 리터럴의 전치도 미리 계산하기
%%%
tag := "C04-LITERAL"
%%%

`foldLiteral`을 작성하자. 전치의 자식이 행렬 리터럴이면 전치가 계산된 새 리터럴을 돌려준다. 다른 자식에는 기존 이중 전치 제거 규칙을 적용한다. 종이에 `transpose (literal sample)`와 `transpose (transpose z)`의 결과 나무를 그리고, 첫 결과에 담기는 행렬의 모양과 원소를 적는다. 그런 뒤 모든 입력에 대한 평가 등식을 증명한다.

```
lake build Chapter04
cp -n exercises/04/C04-LITERAL.lean MyC04Literal.lean
python3 check_exercise.py C04-LITERAL MyC04Literal.lean
```

PowerShell에서는 사본을 만들 때 새 파일 이름을 골라 `Copy-Item 원본 사본`을 사용한다. 검사기는 새 리터럴 생성자, 그 행렬의 모양과 원소, 변수 z로 남는 이중 전치 결과를 따로 검사한다. 평가가 같은 식을 만들었다는 사실만으로는 합격하지 않는다. 필요하면 아래 힌트를 한 단계씩 연다. [풀이](chapter-04/index.html#sol-C04-LITERAL)

:::disclosure
힌트 1 · 리터럴을 다시 감싸는 방법

자식에서 행렬 m을 꺼냈다면 계산이 끝난 행렬은 어느 생성자 안에 넣어야 할까?
:::

:::disclosure
힌트 2 · 두 경우를 따로 검산하기

리터럴 예에서 전치 후 행렬의 축과 원소를 확인한다. 변수가 든 이중 전치는 기존 규칙으로 보낸다.
:::

:::disclosure
힌트 3 · 전체 정리 재사용하기

walk\_value가 요구하는 combine의 국소 법칙을 적고 자식의 생성자로 나눈다.
:::

## C04-WORKSHOP · 가격표 단순화하기
%%%
tag := "C04-WORKSHOP"
%%%

가격표는 금액 하나이거나 안쪽 가격표에 수수료를 더한 것이다. 가장 바깥 생성자 하나를 검사하자. 수수료가 0이면 자식도 0원 수수료로 시작하더라도 그 자식을 그대로 돌려준다. 단순 금액표는 그대로 두고, 양수 수수료이면 수수료 액수와 자식 전체를 그대로 유지한다. 따라서 3원 가격표에 2원 수수료를 붙인 입력에는 이 단계 뒤에도 두 마디가 남아야 한다. 최종 금액 보존과 0원 수수료의 자식 반환을 증명하자. 유지되는 두 경우에 별도 증명이 필요한 구현을 위해 시작 파일에 선택 정리 unchangedTags의 형식을 적었다.

시작 규칙에서 `constructor <;> intro t <;> rfl`을 시도하면 `simplify (Tag.fee 0 t) = t`만 남는다. 금액만 검사하면 이 규칙이 왜 통과하는지 설명하자.

```
cp -n exercises/04/C04-WORKSHOP.lean My04Workshop.lean
python3 check_exercise.py C04-WORKSHOP My04Workshop.lean
```

첫 검사에서 `unsolved goals`와 `⊢` 오른쪽의 목표를 읽자. [풀이](chapter-04/index.html#sol-C04-WORKSHOP)

:::disclosure
힌트 1 · 항등 규칙과 비교하기

항등 함수는 금액을 보존한다. 생성자도 제거하는가?
:::

:::disclosure
힌트 2 · 생성자별로 나누기

바깥 가격표를 나누고 수수료를 경우 분석하자. 자식 안으로 재귀할 필요는 없다.
:::

# 다음 장으로
%%%
tag := "ch04-s4"
%%%

지금까지의 프로그램은 모두 나무이고, `eval`은 자식으로 재귀해 들어가며 실행한다. 컴파일된 코드는 다르다. 왼쪽에서 오른쪽으로 읽는 평평한 명령 목록이다. 5장에서는 이 두 번째 언어, 곧 목표 언어를 더한다. 스택 명령은 입력을 불러오고, 리터럴을 올리고, 전치하고, 더한다. 실행 함수는 이 명령들을 스택 위에서 실행하고, 순차 실행 법칙은 두 명령 목록을 이어 붙였을 때 일어나는 일을 말한다. 이 장의 보존 정리가 모든 나무에서 성립하므로 6장의 컴파일러는 최적화한 식에서 시작해도 원래 식과 같은 반환 행렬이나 모양 오류를 목표로 삼을 수 있다.

# 풀이
%%%
tag := "ch04-solutions"
number := false
%%%

## C04-LITERAL
%%%
tag := "sol-C04-LITERAL"
%%%

리터럴의 전치는 평가기가 하는 것과 같은 행렬 연산을 미리 수행한다. 기존 규칙에 넘기는 경우의 정확성은 `cancelPair_value`에서 얻고, `walk_value`에 국소 법칙을 전달해 모든 식의 정리를 얻는다.

```lean -keep
def foldLiteral : Expr → Expr
  | .lit m => .lit (transpose m)
  | child => cancelPair child

theorem foldLiteral_value (ρ : Env) (e : Expr) :
    eval ρ (walk foldLiteral e) = eval ρ e := by
  apply walk_value
  intro child
  cases child with
  | lit m => rfl
  | var name => exact Chapter04.cancelPair_value ρ (.var name)
  | trans inner => exact Chapter04.cancelPair_value ρ (.trans inner)
  | add l r => exact Chapter04.cancelPair_value ρ (.add l r)
```

## C04-WORKSHOP
%%%
tag := "sol-C04-WORKSHOP"
%%%

이 규칙은 수수료가 0일 때만 수수료 마디를 지우고 나머지 가격표는 그대로 돌려주므로, 모든 경우에 금액이 보존되고 0원 수수료의 경우는 `rfl`로 닫힌다.

```lean -keep
inductive Tag where
  | price (n : Nat)
  | fee (n : Nat) (inner : Tag)

def cost : Tag → Nat
  | .price n => n
  | .fee n t => cost t + n

def simplify : Tag → Tag
  | .fee 0 t => t
  | t => t

theorem tagRule : (∀ t, cost (simplify t) = cost t) ∧ (∀ t, simplify (.fee 0 t) = t) := by
  constructor
  · intro t
    cases t with
    | price n => rfl
    | fee n t => cases n <;> rfl
  · intro t
    rfl
```

```lean -show
end Chapter04
```
