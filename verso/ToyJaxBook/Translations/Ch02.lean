-- English SHA-256: ea271bf755bb12f4954d8058bd8a1a2d6ad199d9e154fdb66ea1dff648510c61
-- Terminology SHA-256: e817dda34330fd6b558abdd6d57032046fc423898be66feda0d02b30414b94e6
import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Translations.Ch01

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "생성자, 함수, 오류" =>
%%%
tag := "ch02"
file := "chapter-02"
%%%

*목표.* 이 장을 마치면 다음을 할 수 있다.

* `Expr`와 `Env`를 만들고, 입력 하나를 바꿨을 때 각 부분식에서 `eval`이 돌려주는 결과를 예측한다.
* `addMatrices`가 언제 실패하고 `shapeMismatch`가 어느 모양을 먼저 담는지 예측하며, 한 축만 검사하는 덧셈을 잡아내는 입력을 설계한다 (C02-PROBE).
* 실패한 덧셈의 오류가 부모 전치를 거쳐 올라가는 과정을 추적한다 (C02-TRACE).
* `Except` 값에 대한 패턴 매칭으로 함수를 정의하고, `constructor`, `intro`, `rfl`로 모든 입력에 대한 계약을 증명한다 (C02-WORKSHOP).

1장에서는 구체적인 행렬로 계산했다. `transpose`에 관한 사실은 증명할 수 있지만, 계산은 이미 아는 행렬에 적용한 Lean 항으로만 존재하고 실패할 일도 없다. 컴파일러에는 더 많은 것이 필요하다. 프로그램 자체를 데이터로 다루고, 입력은 나중에 받고, 모양이 다른 두 행렬의 덧셈처럼 실패할 수 있는 연산을 표현해야 한다.

이 장에서는 Toy JAX의 소스 언어를 만든다. `Expr`는 1장의 레코드와 값으로 만든 리터럴, 이름 붙은 입력, 전치, 덧셈의 나무다. 입력 행렬은 `Env`가 주므로, 입력 x를 전치한 뒤 고정 행렬을 더하는 프로그램을 x의 값을 모르는 채로 저장할 수 있다. `eval`은 생성자마다 나무를 따라가며 `Except` 결과를 돌려준다. 결과는 행렬이거나, 두 피연산자 모양을 담아 모든 부모 마디를 그대로 통과하는 `shapeMismatch` 오류다. 3장에서는 이 생성자별 경우가 각각 증명의 한 갈래가 된다.

```lean -show
namespace Chapter02

open Chapter01 (Matrix shape transpose view sample column)
```

# 값, 식, 입력을 구분하기
%%%
tag := "ch02-s1"
%%%

```lean
inductive Expr where
  | lit (matrix : Matrix)
  | var (name : String)
  | trans (child : Expr)
  | add (left right : Expr)

abbrev Env := String → Matrix

def inputs (x y : Matrix) : Env :=
  fun name => if name == "x" then x else y
```

`Matrix`는 1장에서 사용한 정수 행렬이다. 리터럴 마디는 이 값을 직접 담고, 입력 마디는 조회할 이름을 담는다. 전치는 자식 식 하나를, 덧셈은 왼쪽과 오른쪽 자식을 가진다. `Env`는 이름에 행렬을 대응시키는 함수다. 이 장의 `inputs`에서는 x에 첫 행렬을 주고, y를 포함한 다른 이름에는 둘째 행렬을 준다.

# 같은 모양의 같은 좌표 더하기
%%%
tag := "ch02-s2"
%%%

```lean
inductive EvalError where
  | shapeMismatch (left right : Nat × Nat)
  deriving Repr, DecidableEq

def addMatrices (left right : Matrix) : Except EvalError Matrix :=
  if hr : left.rows = right.rows then
    if hc : left.cols = right.cols then
      .ok ⟨left.rows, left.cols, fun i j =>
        left.entry i j + right.entry (Fin.cast hr i) (Fin.cast hc j)⟩
    else .error (.shapeMismatch (shape left) (shape right))
  else .error (.shapeMismatch (shape left) (shape right))
```

(i, j)의 결과는 왼쪽 (i, j)와 오른쪽 (i, j)의 정수 합이다. 어느 한 축의 길이라도 다르면 `shapeMismatch`에 왼쪽, 오른쪽 모양을 차례로 담는다. `Except` 값의 `.ok`는 성공을, `.error`는 실패를 나타낸다. `if hr : …`는 참인 가지에서 행 수가 같다는 증거 `hr`를 준다. `Fin.cast hr i`는 같은 행 번호 i를 오른쪽 행렬의 유효한 인덱스로 읽는다. 열 인덱스도 같은 방식으로 열 수가 같다는 증거로 옮긴다.

```lean
def eval (ρ : Env) : Expr → Except EvalError Matrix
  | .lit m => .ok m
  | .var name => .ok (ρ name)
  | .trans e => do
    let m ← eval ρ e
    return transpose m
  | .add l r => do
    let left ← eval ρ l
    let right ← eval ρ r
    addMatrices left right
```

`eval`은 리터럴에서 바로 값을 반환하고 입력에서 이름을 조회한다. 전치는 자식 값에 1장의 `transpose`를 적용한다. 덧셈은 왼쪽, 오른쪽 순으로 평가한다. `←` 뒤 계산이 실패하면 그 오류를 그대로 반환하고 다음 줄을 실행하지 않는다. 각 재귀 호출은 현재 식의 자식에 대해 이루어진다.

# 환경에서 x 하나 바꾸기
%%%
tag := "ch02-s3"
%%%

```lean
def workedTree : Expr := .add (.trans (.var "x")) (.lit ⟨3, 2, fun _ _ => 1⟩)

def firstEnv := inputs sample sample
def changedX := inputs column sample
```

`workedTree`에는 x, x의 전치, 고정 리터럴, 뿌리 덧셈이 있다. x를 2×3의 `sample`에서 3×1의 `column`으로 바꾸면 네 위치에 어떤 결과가 생길까? 각 환경에서 뿌리, 왼쪽 전치, 그 자식 x, 오른쪽 리터럴 순서로 모양과 원소 또는 오류를 먼저 적는다.

```lean
inductive Observation where
  | ok (value : (Nat × Nat) × List (List Int))
  | error (reason : EvalError)
  deriving Repr, DecidableEq

def observe (ρ : Env) (e : Expr) : Observation :=
  match eval ρ e with
  | .ok m => .ok (view m)
  | .error reason => .error reason

def subexpressions (e : Expr) : List Expr :=
  e :: match e with
  | .lit _ | .var _ => []
  | .trans child => subexpressions child
  | .add l r => subexpressions l ++ subexpressions r

def results (ρ : Env) (e : Expr) : List Observation :=
  (subexpressions e).map (observe ρ)
```

`observe`는 성공한 행렬을 모양과 행별 원소로 표시하고 오류는 그대로 전달한다. `results`는 뿌리를 먼저 두고 왼쪽 가지 전체, 오른쪽 가지 전체 순서로 부분식을 각각 따로 평가한다. 이 표의 순서는 검산용이다. 한 번의 실행에서 뿌리의 덧셈은 자식 값을 얻은 뒤에 한다.

::::disclosure
예측 뒤 열기 · 실행과 검산

```
lake build Chapter02
lake env lean Chapter02/Start.lean
```

```lean (name := runWorked)
#eval results firstEnv workedTree
#eval results changedX workedTree
```

```leanOutput runWorked
[Chapter02.Observation.ok ((3, 2), [[-1, 2], [0, 3], [1, 4]]),
 Chapter02.Observation.ok ((3, 2), [[-2, 1], [-1, 2], [0, 3]]),
 Chapter02.Observation.ok ((2, 3), [[-2, -1, 0], [1, 2, 3]]),
 Chapter02.Observation.ok ((3, 2), [[1, 1], [1, 1], [1, 1]])]
```

```leanOutput runWorked
[Chapter02.Observation.error (Chapter02.EvalError.shapeMismatch (1, 3) (3, 2)),
 Chapter02.Observation.ok ((1, 3), [[2, 1, 0]]),
 Chapter02.Observation.ok ((3, 1), [[2], [1], [0]]),
 Chapter02.Observation.ok ((3, 2), [[1, 1], [1, 1], [1, 1]])]
```

:::table +header
*
  * 위치
  * 처음
  * x만 교체
*
  * 뿌리 덧셈
  * 3×2, \[\[−1, 2\], \[0, 3\], \[1, 4\]\]
  * 모양 불일치 (1×3, 3×2)
*
  * 왼쪽 전치
  * 3×2, \[\[−2, 1\], \[−1, 2\], \[0, 3\]\]
  * 1×3, \[\[2, 1, 0\]\]
*
  * 전치의 자식 x
  * 2×3, \[\[−2, −1, 0\], \[1, 2, 3\]\]
  * 3×1, \[\[2\], \[1\], \[0\]\]
*
  * 오른쪽 리터럴
  * 3×2, \[\[1, 1\], \[1, 1\], \[1, 1\]\]
  * 같은 모양과 원소
:::

두 환경에서 오른쪽은 같은 리터럴이다. 두 번째 환경에서도 왼쪽 전치 자체는 성공한다. 두 자식의 결과를 더하려는 뿌리에서 처음 오류가 생긴다.
::::

## C02-PROBE · 한 축만 검사하는 덧셈을 구별하기
%%%
tag := "C02-PROBE"
%%%

`x + y`에서 두 입력을 `sample`로 시작한다. y를 고정하고 x만 교체하는 반례 두 개를 만들자. 첫 반례에서는 행 수만, 둘째에서는 열 수만 바꾼다. 행만 비교하는 검사와 열만 비교하는 검사 중 각각 어느 쪽이 그 반례를 통과시킬지 종이에 적는다. 사본에 두 입력과, 실제 평가 결과에 대한 예측을 적는다. 검사기는 조건을 만족하면 어떤 크기와 원소든 받아들인다.

```
lake build Chapter02
cp -n exercises/02/C02-PROBE.lean MyC02Probe.lean
python3 check_exercise.py C02-PROBE MyC02Probe.lean
```

PowerShell에서는 각 복사 명령에 새 사본 이름을 써서 `Copy-Item 원본 사본`으로 실행한다. 시작 상태에서 실패 메시지를 읽고, 수정한 뒤 문제 ID와 함께 `PASS`가 나오는지 확인한다. [풀이](chapter-02/index.html#sol-C02-PROBE)

:::disclosure
힌트 1 · 고정된 쪽부터 쓰기

오른쪽 `sample`의 두 축 길이를 적고 각 시도에서 한 자리만 바꾼다.
:::

:::disclosure
힌트 2 · 오류의 인자 읽기

`addMatrices`가 실패할 때 어느 피연산자의 모양을 첫 인자에 넣는지 살핀다.
:::

## C02-TRACE · 덧셈이 실패하면 그 위의 전치는?
%%%
tag := "C02-TRACE"
%%%

`practiceTree`에 `transpose (x + y)`를 만든다. A는 `inputs sample sample`, B는 `inputs column sample`이다. 두 환경의 관찰을 뿌리, 덧셈, x, y의 순서로 `traceA`와 `traceB`에 적는다. 관찰 하나는 `.ok ((rows, cols), entriesByRow)` 또는 `.error (.shapeMismatch leftShape rightShape)` 꼴이다. rows와 cols는 행 수와 열 수, entriesByRow는 행 목록, leftShape와 rightShape는 왼쪽과 오른쪽 모양이다.

```
lake build Chapter02
cp -n exercises/02/C02-TRACE.lean MyC02Trace.lean
python3 check_exercise.py C02-TRACE MyC02Trace.lean
```

[풀이](chapter-02/index.html#sol-C02-TRACE)

:::disclosure
힌트 1 · 두 종류의 부모 구별하기

전치에는 자식 하나, 덧셈에는 두 자식이 들어간다. 어느 쪽이 이 나무의 뿌리인가?
:::

:::disclosure
힌트 2 · 아래에서 계산하고 위에서 기록하기

x와 y의 값부터 구한다. 덧셈에서 모양을 먼저 대조하고, 전치에 넘겨지는 것이 성공 값인지 오류인지 확인한다. 결과 목록은 뿌리부터 적는다.
:::

## C02-WORKSHOP · 소포 조회하기
%%%
tag := "C02-WORKSHOP"
%%%

소포 조회 결과가 Except로 주어진다. route의 두 갈래를 구현해 실패 이유를 보존하고 성공한 경유지 수에는 1을 더하자. 임의의 입력에 대해 두 계약을 증명하자.

`∀`는 모든 입력에 대해, `∧`는 두 명제가 함께 성립한다는 뜻이다. `done`을 아래 세 줄로 바꿔 실행하자. `constructor`가 목표를 둘로 나누고 `·` 뒤의 전술은 왼쪽 목표만 다룬다. `intro x`는 임의의 입력에 이름을 붙인다.

```
  constructor
  · intro x
    rfl
```

시작 함수에서는 `rfl`이 `route (Except.ok x) = Except.ok (x + 1)`에서 실패한다. 함수를 고치고 같은 세 줄을 다시 실행하면 왼쪽 목표가 닫힌다. 오른쪽에는 `⊢ ∀ (msg : String), route (Except.error msg) = Except.error msg`가 남는다. 이 목표를 직접 증명하자.

```
cp -n exercises/02/C02-WORKSHOP.lean My02Workshop.lean
python3 check_exercise.py C02-WORKSHOP My02Workshop.lean
```

첫 검사에서 `unsolved goals`와 `⊢` 오른쪽의 목표를 읽자. [풀이](chapter-02/index.html#sol-C02-WORKSHOP)

:::disclosure
힌트 1 · 수를 담는 생성자 찾기

어느 생성자가 수를 담는가?
:::

:::disclosure
힌트 2 · 생성자별로 나누기

조회 결과를 패턴 매칭하자. 생성자를 고르면 각 계약의 양변을 계산할 수 있다.
:::

# 다음 장으로
%%%
tag := "ch02-s4"
%%%

지금까지는 나무 하나를 환경 하나에서 `eval`로 확인했고, 그 실행은 시도하지 않은 입력에 대해 아무것도 말해 주지 않는다. 3장에서는 나무를 변환한다. 자식 하나인 전치와 자식 둘인 덧셈을 재귀적으로 재조립하고, 그 결과가 모든 식과 모든 환경에서 같은 행렬이나 같은 오류를 돌려준다는 것을 구조적 귀납으로 증명한다.

# 풀이
%%%
tag := "ch02-solutions"
number := false
%%%

## C02-PROBE
%%%
tag := "sol-C02-PROBE"
%%%

x를 4×3으로 바꾸면 열 수만 검사하는 규칙은 오류를 놓친다. 2×1로 바꾸면 행 수만 검사하는 규칙이 놓친다. 두 오류 모두 실제 왼쪽 모양과 그대로 둔 오른쪽 2×3을 담는다.

```lean -keep
def rowMismatch : Matrix := ⟨4, 3, fun _ _ => 1⟩
def colMismatch : Matrix := ⟨2, 1, fun _ _ => 1⟩

def rowPrediction : Observation := .error (.shapeMismatch (4, 3) (2, 3))
def colPrediction : Observation := .error (.shapeMismatch (2, 1) (2, 3))
```

## C02-TRACE
%%%
tag := "sol-C02-TRACE"
%%%

A에서는 덧셈이 각 원소를 두 배로 만들고 바깥 마디가 그 결과를 전치한다. B에서는 안쪽 덧셈이 3×1과 2×3을 더하지 못한다. 바깥 전치는 이 오류를 그대로 돌려준다. y를 단독으로 평가하면 두 환경에서 같은 값이 나온다.

```lean -keep
def practiceTree : Expr := .trans (.add (.var "x") (.var "y"))

def traceA : List Observation :=
  [.ok ((3, 2), [[-4, 2], [-2, 4], [0, 6]]),
   .ok ((2, 3), [[-4, -2, 0], [2, 4, 6]]),
   .ok ((2, 3), [[-2, -1, 0], [1, 2, 3]]),
   .ok ((2, 3), [[-2, -1, 0], [1, 2, 3]])]

def traceB : List Observation :=
  [.error (.shapeMismatch (3, 1) (2, 3)),
   .error (.shapeMismatch (3, 1) (2, 3)),
   .ok ((3, 1), [[2], [1], [0]]),
   .ok ((2, 3), [[-2, -1, 0], [1, 2, 3]])]
```

## C02-WORKSHOP
%%%
tag := "sol-C02-WORKSHOP"
%%%

route가 입력 생성자에 따라 계산되므로 두 갈래 모두 임의 입력을 도입한 뒤 rfl로 닫힌다. 아래 풀이의 `<;>`는 다음 전술을 남은 각 목표에 적용한다.

```lean -keep
def route (lookup : Except String Nat) : Except String Nat :=
  match lookup with
  | .error reason => .error reason
  | .ok n => .ok (n + 1)

theorem parcelRoute : (∀ n, route (.ok n) = .ok (n + 1)) ∧
    (∀ msg, route (.error msg) = .error msg) := by
  constructor <;> intro x <;> rfl
```

```lean -show
end Chapter02
```
