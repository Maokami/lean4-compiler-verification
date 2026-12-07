-- English SHA-256: c460fd2460a1e223a2ea0c98a5d7d766feb75b45748cb6eb050e30b3c0c8295e
-- Terminology SHA-256: d42c6da3bb02311cf798895f490da7f828b0e4dbafb1bd8d5c9c29abf2084fcb
import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Translations.Ch01
import ToyJaxBook.Translations.Ch02

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Except로 실행 이어가기" =>
%%%
tag := "ch05"
file := "chapter-05"
%%%

*목표.* 이 장을 마치면 다음을 할 수 있다.

* 각 명령 직전의 스택을 그리고, 실행이 스택으로 끝나는지, `stackUnderflow`로 끝나는지, 왼쪽 피연산자의 모양이 먼저 오는 모양 불일치로 끝나는지 예측한다 (C05-PROBE).
* 임의의 시작 스택 위에 피연산자를 준비하면서 이미 있던 값은 보존하는 명령열을 작성한다 (C05-TRANSFER).
* `run_append`로 뒷부분이 받는 스택을 설명하고, 앞부분의 오류가 왜 전체 실행의 오류가 되는지 설명한다 (C05-TRANSFER).
* 재귀 호출 사이에 달라지는 인자를 일반화해 `run_append` 같은 순차 실행 법칙을 귀납으로 증명한다 (C05-WORKSHOP).

4장까지 Toy JAX에는 소스 언어와 평가기, 그리고 결과 행렬이나 모양 오류를 보존한다고 증명한 최적화기가 있다. 이 모두가 나무를 다룬다. 평가기는 식의 자식으로 들어갔다가 부모로 돌아오면서 중간값을 얻는다. 컴파일러의 출력은 나무가 아니라 평평한 명령 목록이며, 지금까지의 도구로는 그런 프로그램을 표현할 수도, 그 의미를 말할 수도 없다.

이 장에서는 두 번째 언어, 곧 목표 언어를 더한다. `Instr`는 입력을 불러오거나, 리터럴을 올리거나, 전치하거나, 더한다. `run`은 명령을 왼쪽에서 오른쪽으로 읽으며 다음 명령에 필요한 중간값을 `Stack`에 쌓고, 첫 `VMError`에서 멈춘다. 명령에 피연산자가 모자라면 `stackUnderflow`, 덧셈이 실패하면 2장의 `EvalError`를 감싼 `VMError.eval`이다. 핵심 법칙은 `run_append`다. 이어 붙인 두 명령열을 실행한 결과는 앞부분을 실행하고 그 스택을 뒷부분에 넘긴 결과와 같다. 실행 중 달라지는 스택을 일반화한 뒤 귀납으로 이 법칙을 증명한다. 6장에서는 이 법칙으로 컴파일된 모든 프로그램의 뒷부분을 설명한다.

```lean -show
namespace Chapter05

open Chapter01 (Matrix sample column transpose view)
open Chapter02 (Env EvalError addMatrices inputs)
```

# 높이가 같으면 덧셈도 성공할까?
%%%
tag := "ch05-s1"
%%%

리스트의 맨 앞이 스택의 꼭대기다. `load`는 2장의 환경에서 이름을 찾아 그 행렬을 올리고, `push`는 명령에 담긴 행렬 리터럴을 올린다. `transpose`는 맨 위 행렬을 전치한 행렬로 바꾼다. `add`는 맨 위를 오른쪽, 그 아래를 왼쪽으로 읽고, 성공하면 두 값을 합 하나로 바꾼다. 행렬의 모양과 원소 표기는 1장의 것을 그대로 쓴다.

```lean
inductive Instr where
  | load (name : String)
  | push (matrix : Matrix)
  | transpose
  | add

abbrev Stack := List Matrix

inductive VMError where
  | stackUnderflow (needed : Nat)
  | eval (reason : EvalError)
  deriving Repr, DecidableEq
```

`sample`은 2×3의 \[\[−2, −1, 0\], \[1, 2, 3\]\]이고, `column`은 3×1의 \[\[2\], \[1\], \[0\]\]이다. 아래 세 경우의 `add` 직전 높이와 결과를 먼저 적어 보자. 오류에 모양이 들어간다면 어느 쪽 모양이 먼저 나오는가?

```lean
def pairLoads : List Instr := [.load "x", .load "y"]
```

1. 빈 스택에서 `[.load "x", .add]`를 실행한다. x는 `sample`이다.
2. 빈 스택에서 `pairLoads ++ [.add]`를 실행한다. x는 `sample`, y는 `column`이다.
3. 두 번째 경우에서 y만 `sample`로 바꾼다.

::::disclosure
예측 뒤 열기 · 스택과 결과

```
lake build Chapter05
lake env lean Chapter05/Start.lean
```

1. 높이 1에서 `stackUnderflow 2`가 난다. 2는 필요한 피연산자 개수다.
2. 높이 2에서 스택은 꼭대기부터 \[y, x\]다. `shapeMismatch (2, 3) (3, 1)`의 두 모양은 왼쪽 x, 오른쪽 y 순이다.
3. 높이는 여전히 2다. 각 위치에서 같은 원소 두 개를 더하므로 스택에는 2×3의 \[\[−4, −2, 0\], \[2, 4, 6\]\] 하나가 남는다.
::::

# 한 명령에서 행렬 연산 재사용하기
%%%
tag := "ch05-s2"
%%%

`step`은 먼저 스택 패턴으로 피연산자의 개수를 확인한다. `right :: left :: rest`가 맞으면 2장의 `addMatrices left right`가 행과 열을 비교하고 원소를 더한다. VM은 이 함수가 반환하는 `EvalError`를 `VMError.eval` 안에 넣어 두 모양을 그대로 전달한다. 빈 스택의 전치는 `stackUnderflow 1`을 반환한다. `observeStack`은 성공한 스택의 각 행렬을 모양과 원소 표로 표시한다.

```lean
def step (ρ : Env) : Instr → Stack → Except VMError Stack
  | .load name, stack => .ok (ρ name :: stack)
  | .push m, stack => .ok (m :: stack)
  | .transpose, m :: rest => .ok (transpose m :: rest)
  | .transpose, [] => .error (.stackUnderflow 1)
  | .add, right :: left :: rest => do
    let sum ← (addMatrices left right).mapError VMError.eval
    return sum :: rest
  | .add, _ => .error (.stackUnderflow 2)
```

```lean
inductive Observation where
  | ok (stack : List ((Nat × Nat) × List (List Int)))
  | error (reason : VMError)
  deriving Repr, DecidableEq

def observeStack : Except VMError Stack → Observation
  | .ok stack => .ok (stack.map view)
  | .error reason => .error reason
```

`x + transpose (literal (transpose sample))`에 해당하는 명령열을 손으로 써 보자. 왼쪽 x를 먼저 올린다. 오른쪽 식의 리터럴을 올린 뒤 전치하면 오른쪽 계산이 끝나므로, 그다음에 덧셈을 실행할 수 있다.

```lean
def literalSum : List Instr := [.load "x", .push (transpose sample), .transpose, .add]
```

처음에 `column`이 하나 있고 x는 `sample`이다. `push` 직후 꼭대기의 리터럴은 3×2의 \[\[−2, 1\], \[−1, 2\], \[0, 3\]\]이다. 전치 후에는 2×3의 `sample`로 돌아온다. `add`는 위의 2×3 두 개만 소비한다. 꼭대기부터 합 \[\[−4, −2, 0\], \[2, 4, 6\]\], 처음의 열 \[\[2\], \[1\], \[0\]\] 순서로 남는다.

# 앞부분의 결과로 뒷부분 실행하기
%%%
tag := "ch05-s3"
%%%

`run`은 빈 명령열에서 받은 스택을 그대로 반환한다. 명령이 하나 이상이면 `step`으로 새 스택을 얻고 남은 명령에 넘긴다. 이때 `let next ← ...`는 첫 오류를 만나면 그 오류를 반환한다. 다음 명령은 성공해 새 스택을 얻었을 때 실행된다.

```lean
def run (ρ : Env) : List Instr → Stack → Except VMError Stack
  | [], stack => .ok stack
  | instr :: code, stack => do
    let next ← step ρ instr stack
    run ρ code next
```

`run_append`는 명령열 `first ++ second`를 한 번에 실행한 결과가 `first`의 실행 결과에 `second`를 잇는 것과 같다는 정리다. 우변의 `>>=`는 앞부분이 성공하면 그 스택을 뒷부분에 넘기고, 실패하면 같은 오류를 전파한다. `first`에 대해 귀납한다. 앞부분이 비었으면 양변이 `second`를 처음 스택에서 실행한다. 첫 명령이 실패하면 양변에 같은 오류가 남는다. 성공하면 그 명령이 만든 `next`에서 귀납 가설을 쓴다. `generalizing stack` 덕분에 귀납 가설을 이 새 스택에 적용할 수 있다.

```lean
theorem run_append (ρ : Env) (first second : List Instr) (stack : Stack) :
    run ρ (first ++ second) stack =
      (run ρ first stack >>= run ρ second) := by
  induction first generalizing stack with
  | nil => rfl
  | cons instr code ih =>
    simp only [List.cons_append, run]
    cases step ρ instr stack with
    | error reason => rfl
    | ok next => exact ih next
```

x와 y가 둘 다 `sample`이면 `pairLoads`의 두 값이 뒷부분 `[.add, .transpose]`에 전달된다. 최종 스택은 3×2의 \[\[−4, 2\], \[−2, 4\], \[0, 6\]\] 하나다. y가 `column`이면 `pairLoads ++ [.add]`에서 먼저 `shapeMismatch (2, 3) (3, 1)`이 난다. 뒤에 `[.add]`를 더 붙여도 관찰되는 오류는 같다.

```lean (name := tryAppend)
#eval observeStack (run (inputs sample sample) (pairLoads ++ [.add, .transpose]) [])
#eval observeStack (run (inputs sample column) ((pairLoads ++ [.add]) ++ [.add]) [])
```

```leanOutput tryAppend
Chapter05.Observation.ok [((3, 2), [[-4, 2], [-2, 4], [0, 6]])]
```

```leanOutput tryAppend
Chapter05.Observation.error (Chapter05.VMError.eval (Chapter02.EvalError.shapeMismatch (2, 3) (3, 1)))
```

::::disclosure
실행 뒤 열기 · 1절과 2절 실행 결과

앞의 두 절의 실행에는 `step`과 `run`이 필요한데 이 지점에 와서야 둘 다 정의되므로, 그 실행 결과를 여기에 모아 둔다.

```lean (name := tryHeights)
#eval observeStack (run (inputs sample sample) [.load "x", .add] [])
#eval observeStack (run (inputs sample column) (pairLoads ++ [.add]) [])
#eval observeStack (run (inputs sample sample) (pairLoads ++ [.add]) [])
```

```leanOutput tryHeights
Chapter05.Observation.error (Chapter05.VMError.stackUnderflow 2)
```

```leanOutput tryHeights
Chapter05.Observation.error (Chapter05.VMError.eval (Chapter02.EvalError.shapeMismatch (2, 3) (3, 1)))
```

```leanOutput tryHeights
Chapter05.Observation.ok [((2, 3), [[-4, -2, 0], [2, 4, 6]])]
```

```lean (name := tryLiteral)
#eval observeStack (run (inputs sample column) literalSum [column])
```

```leanOutput tryLiteral
Chapter05.Observation.ok [((2, 3), [[-4, -2, 0], [2, 4, 6]]), ((3, 1), [[2], [1], [0]])]
```
::::

## C05-PROBE · 전치 뒤의 높이와 모양 예측하기
%%%
tag := "C05-PROBE"
%%%

세 실행은 모두 빈 스택에서 시작한다. 각 실행에서 `add` 직전의 스택을 꼭대기부터 그린 뒤, 시작 파일의 세 예측에 최종 스택이나 오류를 적는다. 모양은 (행, 열)이고 성공한 스택은 꼭대기 행렬부터 적는다.

1. `shortPrediction`은 x가 `sample`, y가 `column`일 때 `[.load "y", .add]`의 결과다.
2. `mismatchPrediction`은 같은 환경에서 `[.load "y", .load "x", .transpose, .add]`의 결과다.
3. `repairedPrediction`은 두 번째 명령열에서 x만 `transpose column`으로 바꾼 결과다.

```
cp -n exercises/05/C05-PROBE.lean MyC05Probe.lean
python3 check_exercise.py C05-PROBE MyC05Probe.lean
```

[풀이](chapter-05/index.html#sol-C05-PROBE)

:::disclosure
힌트 1 · 높이부터 세기

load 하나는 높이를 1만큼 늘린다. 전치는 꼭대기 하나를 바꾼다. 각 경우 add에서 꺼낼 값이 둘 있는지 확인한다.
:::

:::disclosure
힌트 2 · 덧셈의 왼쪽 찾기

두 load 중 먼저 실행한 것이 왼쪽 값이다. transpose가 바꾼 값의 모양을 따로 적는다.
:::

:::disclosure
힌트 3 · 성공한 스택 그리기

`transpose column`을 한 번 더 전치한 뒤 y의 각 원소와 더한다. 피연산자 둘을 소비하고 합을 하나 올린다.
:::

## C05-TRANSFER · 뒷부분에 넘길 스택 만들기
%%%
tag := "C05-TRANSFER"
%%%

두 명령열을 직접 작성한다. `prepare`는 `transpose x + literal column`의 두 피연산자를 임의의 시작 스택 위에 준비한다. 이 단계에서는 덧셈을 실행하지 않는다. `combine`은 두 피연산자를 합 하나로 바꾼다. x는 매번 환경에서 읽고, 어떤 값을 미리 스택에 넣어 두더라도 그 값은 원래 순서대로 보존한다.

새 입력 x가 1×3의 \[\[−1, 0, 1\]\]이고 시작 스택에 `sample`이 있다. 종이에 `prepare`가 끝난 스택과 `prepare ++ combine ++ [.transpose]`의 최종 스택을 그린다. 이어 빈 스택에서 마지막 명령을 `.add`로 바꿔 첫 오류를 찾는다. x가 새 입력일 때와 `sample`일 때를 비교한다. 힌트와 풀이를 열기 전에 사본에 명령을 적어 검사한다.

```
cp -n exercises/05/C05-TRANSFER.lean MyC05Transfer.lean
python3 check_exercise.py C05-TRANSFER MyC05Transfer.lean
```

모든 명령은 `pilot/`에서 실행한다. PowerShell에서는 새 파일 이름을 골라 `Copy-Item 원본 사본`으로 시작 파일을 복사한다. [풀이](chapter-05/index.html#sol-C05-TRANSFER)

:::disclosure
힌트 1 · 준비를 끝낸 순간

스택의 꼭대기부터 오른쪽 피연산자, 왼쪽 피연산자, 시작 스택이 있어야 한다.
:::

:::disclosure
힌트 2 · 바꿀 값의 위치

transpose는 꼭대기에만 적용된다. x가 꼭대기인 동안 전치한 다음 리터럴을 올린다.
:::

:::disclosure
힌트 3 · 뒷부분의 입구

앞부분에 오류가 없으면 합 하나와 시작 스택이 뒷부분으로 넘어간다. 이어 붙인 add에 값이 몇 개 전달되는지 센다.
:::

## C05-WORKSHOP · 승차권 묶음 처리하기
%%%
tag := "C05-WORKSHOP"
%%%

```lean -show
namespace Workshop
```

```lean
def book : List Nat → Nat → Except String Nat
  | [], seats => .ok seats
  | n :: ns, seats => if n ≤ seats then book ns (seats - n) else .error "full"

abbrev BatchAppend :=
  ∀ (xs ys : List Nat) (seats : Nat),
    book (xs ++ ys) seats = (book xs seats >>= book ys)

example : book [2, 1] 4 = .ok 1 := rfl
example : book [2, 2] 3 = .error "full" := rfl
```

```lean -show
end Workshop

open Chapter05.Workshop (book)
```

승객 그룹마다 남은 좌석에서 요청 수만큼 차감하며 부족하면 실패한다. 주어진 book 정의를 그대로 두고 batch의 증명만 편집하자. 두 묶음을 차례로 처리할 때 첫 묶음의 남은 좌석을 둘째에 넘기고 첫 실패는 그대로 전파함을 증명하자.

`induction xs` 다음 줄에 `case nil => rfl`을 넣자. 남은 갈래의 가설에는 현재 `seats`가 들어 있다. 재귀 호출이 실제 받는 좌석 수를 찾아보자.

이전 버전의 풀이가 있다면 새 시작 파일을 다른 이름으로 복사하고 `:= by` 뒤의 증명만 옮기자. 위 정의는 `Chapter05.Workshop`에서 가져온다.

```
cp -n exercises/05/C05-WORKSHOP.lean My05Workshop.lean
python3 check_exercise.py C05-WORKSHOP My05Workshop.lean
```

첫 검사에서 `unsolved goals`와 `⊢` 오른쪽의 목표를 읽자. [풀이](chapter-05/index.html#sol-C05-WORKSHOP)

:::disclosure
힌트 1 · 바뀌는 인자 찾기

재귀 호출에서 달라지는 인자는 무엇인가?
:::

:::disclosure
힌트 2 · seats를 일반화해 귀납하기

좌석을 일반화하고 첫 묶음에 귀납하자. cons 갈래에서는 요청이 들어맞는지 나누자.
:::

# 다음 장으로
%%%
tag := "ch05-s4"
%%%

이 장에서는 각 명령열을 직접 적었고, 명령 목록과 그것이 계산해야 할 식을 잇는 것은 아직 없다. 6장에서는 식의 각 생성자에서 명령을 만드는 컴파일러를 더하고, 모든 식에 대해 그 정확성을 증명한다. 정리는 임의의 시작 스택과 임의의 뒷부분에 대해 성립해야 한다. 성공한 식은 시작 스택 위에 결과 하나를 올린 뒤 뒷부분을 실행하고, 실패한 식은 그 첫 오류를 반환한다. 덧셈의 귀납 단계에서는 오른쪽 자식의 코드가 남은 상태에 왼쪽 자식의 귀납 가설을 적용한다. 이어서 왼쪽 값이 스택에 올라간 상태에 오른쪽 자식의 귀납 가설을 적용한다. 마지막으로 컴파일러 정리를 4장의 최적화기 정리와 합성한다.

# 풀이
%%%
tag := "ch05-solutions"
number := false
%%%

## C05-PROBE
%%%
tag := "sol-C05-PROBE"
%%%

첫 번째는 열 하나뿐이다. 두 번째는 오른쪽 x가 전치되어 3×2가 인자로 들어오고, 왼쪽 y는 3×1이다. 세 번째에서는 x가 1×3으로 시작하므로 전치 뒤 y와 같은 열이 된다. \[\[2\], \[1\], \[0\]\]의 각 원소를 두 배로 만들면 된다.

```lean -keep
def shortPrediction : Observation := .error (.stackUnderflow 2)
def mismatchPrediction : Observation := .error (.eval (.shapeMismatch (3, 1) (3, 2)))
def repairedPrediction : Observation := .ok [((3, 1), [[4], [2], [0]])]
```

## C05-TRANSFER
%%%
tag := "sol-C05-TRANSFER"
%%%

준비가 끝나면 꼭대기부터 `column`, 전치한 x, `sample`이다. 합은 3×1의 \[\[1\], \[1\], \[1\]\]이므로 뒷부분의 전치까지 실행하면 \[\[1, 1, 1\]\]이 `sample` 위에 남는다. 빈 스택으로 시작할 때 x가 1×3이면 앞부분은 성공하지만 마지막 `add`에는 값 하나만 전달된다. x가 2×3이면 앞부분의 덧셈에서 먼저 `shapeMismatch (3, 2) (3, 1)`이 난다. 전체 명령열을 실행한 호출자가 보는 오류는 바로 이 모양 오류다.

```lean -keep
def prepare : List Instr := [.load "x", .transpose, .push column]
def combine : List Instr := [.add]
```

## C05-WORKSHOP
%%%
tag := "sol-C05-WORKSHOP"
%%%

`seats`를 일반화한 채 첫 묶음에 귀납하면 귀납 가설을 남은 좌석 수에 적용할 수 있다. 각 경우는 `book`을 펼치고 요청이 들어맞는지 나누어 닫는다.

```lean -keep
theorem batch (xs ys : List Nat) (seats : Nat) :
    book (xs ++ ys) seats = (book xs seats >>= book ys) := by
  induction xs generalizing seats with
  | nil => rfl
  | cons n ns ih =>
    by_cases h : n ≤ seats <;> simp [book, h, ih] <;> rfl
```

```lean -show
end Chapter05
```
