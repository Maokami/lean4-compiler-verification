-- English SHA-256: 4a93379f65fbf4265d2b17df79249aff107da0c8776935c142e210f6764e2a75
-- Terminology SHA-256: ca227b4464af20476f85d814c9a8712e5df771ec144f0b208082b8bc309e3b50
import VersoManual
import ToyJaxBook.Disclosure

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "값, 타입, 증명" =>
%%%
tag := "ch01"
file := "chapter-01"
%%%

여섯 장에 걸쳐 작은 텐서 식 언어 Toy JAX와 함께 최적화기, 스택 기계, 컴파일러를 만든다. 그런 다음 컴파일한 프로그램이 원래 식과 같은 행렬이나 같은 오류를 돌려준다는 것을 Lean 4로 증명한다. 테스트는 시도한 입력만 확인한다. 증명은 모든 입력을 다룬다. 증명을 쓰려면 몇 가지 기본 도구가 필요하다. 값, 값의 타입, 그리고 Lean이 확인할 수 있는 등식이다.

이 장에서는 숫자로 시작해, 이후 모든 장이 계산에 쓰는 행렬로 이 도구들을 익힌다. 행 두 줄에 각각 세 원소가 있다. 전치하면 몇 행 몇 열이 되고 왼쪽 위의 원소들은 어디로 갈까? 먼저 종이에 새 모양을 그리고, 계산을 등식으로 써서 Lean으로 확인하자. 마지막으로 모든 행렬에 대해 성립하는 사실을 증명한다. 그중 `transpose_twice`는 3장과 4장에서 다시 쓴다.

*목표.* 이 장을 마치면 다음을 할 수 있다.

* Lean 파일을 실행하고 `#eval`이 출력하는 값과 `#check`가 출력하는 타입을 읽는다. 등식의 타입이 `Prop`임도 확인한다.
* 전치한 행렬의 모양과 원소를 예측하고, 그 예측을 등식으로 써서 `rfl`로 증명한다 (C01-CALC, C01-WORKSHOP).
* `transpose`와 `fakeTranspose`를 구별하는 입력 두 개를 고른다. 하나는 모양으로, 다른 하나는 원소로 구별한다 (C01-PROBE).
* 끝나지 않은 증명의 문맥과 목표를 읽고, `transpose_twice`로 재작성해 모든 행렬에 대한 등식을 증명한다 (C01-GOAL, C01-TRANSFER).

```lean -show
namespace Chapter01
```

# 설치하고 첫 결과 보기
%%%
tag := "ch01-s1"
%%%

VS Code에서는 Lean 4 확장의 Setup Guide를 완료한다. 터미널만 쓴다면 수동 안내에서 버전 관리자 `elan`을 설치한다. 실습 검사에는 Python 3도 필요하다. [공식 설치](https://lean-lang.org/install/) · [수동 설치](https://lean-lang.org/install/manual/)

실습 파일은 두 가지 방법으로 준비한다. [실습 파일](practice/index.html) 페이지에서 practice.zip을 내려받아 빈 폴더에 풀거나, 교재 저장소의 체크아웃을 쓴다. 어느 쪽이든 Lean 프로젝트는 `pilot/`에 있다. 아래 명령은 압축을 푼 폴더나 저장소 폴더에서 실행한다. 이미 `pilot/`에 있다면 첫 줄을 건너뛴다.

```
cd pilot
elan toolchain install leanprover/lean4:v4.36.0
lean --version
python3 --version
lean Chapter01/First.lean
```

Lean은 버전 4.36.0을 보고해야 한다. 실행이 여기서 실패하면 먼저 설치와 현재 폴더를 확인한다. 뒤 과제에서 만나는 미해결 목표는 연습의 일부다.

```lean (name := firstTerms)
#eval (2 + 3 : Nat)
#check (2 + 3 : Nat)
#check ((2 + 3 : Nat) = 5)
```

```leanOutput firstTerms
5
```

```leanOutput firstTerms
2 + 3 : Nat
```

```leanOutput firstTerms
2 + 3 = 5 : Prop
```

콜론 다음에는 증명할 명제를, `:=` 다음에는 그 명제의 증명 항을 쓴다. `rfl`은 양변이 정의에 따라 같은 식으로 줄어드는 등식에 쓸 수 있다.

```lean (name := inspectProof)
theorem fiveProof : (2 + 3 : Nat) = 5 := rfl

#check fiveProof
```

```leanOutput inspectProof
Chapter01.fiveProof : 2 + 3 = 5
```

처음 두 줄은 5와 Nat을 보여 준다. 셋째 줄에서 등식 전체의 타입은 Prop이다. 마지막 줄의 항에는 바로 그 등식이 타입으로 붙는다. First.lean의 사본에서 fiveProof 정의의 5를 6으로 바꾸고 다시 실행하면 rfl로 양변이 같음을 보일 수 없다는 진단이 나온다.

두 계산의 결과를 먼저 예상하고 연습 파일에서 확인하자.

```lean (name := addValues)
#eval (3 + 0, 0 + 3)
```

```leanOutput addValues
(3, 3)
```

출력은 `(3, 3)`이다. 이 실행은 입력 3 하나만 확인한다. 이제 3 대신 아직 값을 모르는 자연수 `n`을 넣어 보자. `n + 0 = n`과 `0 + n = n` 중 어느 등식이 `rfl`로 닫힐까?

```lean
example (n : Nat) : n + 0 = n := by rfl
```

자연수 덧셈은 둘째 인수를 보고 계산한다. 그 자리가 0이면 `n + 0`은 `n`으로 줄어든다. 이처럼 양변이 같은 식으로 줄어들 때 Lean은 양변이 정의적으로 같다고 본다.

```lean +error (name := addLeftAttempt)
example (n : Nat) : 0 + n = n := by rfl
```

```leanOutput addLeftAttempt
Tactic `rfl` failed: The left-hand side
  0 + n
is not definitionally equal to the right-hand side
  n

n : Nat
⊢ 0 + n = n
```

마지막 줄만 실행해 보자. 교재를 빌드할 때 이 진단을 확인한다. `⊢` 위에는 임의의 자연수 `n`이 주어져 있고, 오른쪽에는 아직 증명할 등식이 남아 있다. `0 + n`에서는 둘째 인수의 값을 몰라 계산이 멈춘다.

```lean
example (n : Nat) : 0 + n = n := by
  exact Nat.zero_add n
```

`Nat.zero_add`는 모든 자연수에 대해 이 등식을 증명한 정리다. 여기에 현재 목표의 `n`을 주면 필요한 타입의 증명이 생기므로 `exact`가 목표를 닫는다.

이제 행렬 예제를 빌드하고 실행하자.

```
lake build Chapter01
lake env lean Chapter01/Start.lean
```

# 행, 열, 원소
%%%
tag := "ch01-s2"
%%%

```lean
structure Matrix where
  rows : Nat
  cols : Nat
  entry : Fin rows → Fin cols → Int
```

`Matrix`는 행 수와 열 수, 두 좌표에서 정수를 읽는 함수를 갖는 레코드다. `Fin n`은 0 이상 n 미만인 인덱스의 타입이다. 첫 좌표는 행, 둘째는 열이다. 이 타입의 인덱스가 범위를 보장한다. 예를 들어 2행 3열 행렬에서 행 인덱스 2는 만들 수 없다. 모양은 원소와 따로 저장하므로 0행 3열과 0행 0열도 구별된다.

```lean
def transpose (m : Matrix) : Matrix :=
  ⟨m.cols, m.rows, fun i j => m.entry j i⟩

def shape (m : Matrix) : Nat × Nat := (m.rows, m.cols)
```

```lean
def sample : Matrix :=
  ⟨2, 3, fun i j => Int.ofNat (3 * i.val + j.val) - 2⟩
```

`⟨…⟩`에는 레코드의 필드를 선언 순서대로 넣는다. 전치는 두 축의 길이를 바꾸고, 결과의 원소 (i, j)를 원본의 (j, i)에서 읽는다. 예제 생성 함수에서 `i.val`은 범위 증거를 뺀 자연수 인덱스다. `Int.ofNat`으로 인덱스 계산 결과를 정수로 옮기므로 2를 빼면 음수가 나올 수 있다.

# 검산을 등식으로 쓰기
%%%
tag := "ch01-s3"
%%%

```lean
def toRows (m : Matrix) : List (List Int) :=
  (List.finRange m.rows).map fun i => (List.finRange m.cols).map (m.entry i)

def view (m : Matrix) : (Nat × Nat) × List (List Int) := (shape m, toRows m)
```

`toRows`는 유효한 행과 열 인덱스를 순서대로 나열해 내용을 표시한다. `view`는 모양과 원소를 함께 출력한다. 2×3 예제의 원소 (0, 2)는 0이고 전치 뒤 (2, 0)에서 읽힌다. 첫 실행의 두 값과 마지막 명제의 타입을 확인한다.

```lean (name := firstRun)
#eval view sample
#eval view (transpose sample)
#check (shape (transpose sample) = (3, 2))
```

```leanOutput firstRun
((2, 3), [[-2, -1, 0], [1, 2, 3]])
```

```leanOutput firstRun
((3, 2), [[-2, 1], [-1, 2], [0, 3]])
```

```leanOutput firstRun
shape (transpose sample) = (3, 2) : Prop
```

`#eval`은 값을 계산하고 `#check`는 타입을 출력한다. 등식의 타입은 `Prop`이다. `theorem` 다음에 증명할 명제를 쓰고 `:= by` 뒤에는 증명 지시를 쓴다. 정의의 계산으로 양변이 같으면 `rfl`로 닫는다.

```lean
theorem computed : shape (transpose sample) = (3, 2) := by
  rfl
```

같은 입력에 올바른 전치와 가짜 전치를 적용해 보자. 가짜 전치는 입력을 그대로 반환한다. 실행의 마지막 한 줄은 두 결과의 모양을 이 순서대로 비교한다. 정사각형에서는 모양만 비교하는 검사로 무엇을 놓칠까?

```lean (name := runCandidates)
def fakeTranspose (m : Matrix) : Matrix := m

#eval [shape (transpose sample), shape (fakeTranspose sample)]
```

```leanOutput runCandidates
[(3, 2), (2, 3)]
```

## C01-CALC · 열 하나를 전치하기
%%%
tag := "C01-CALC"
%%%

```lean
def column : Matrix :=
  ⟨3, 1, fun i _ => 2 - Int.ofNat i.val⟩
```

`column`을 손으로 채운 뒤 전치의 모양과 행을 예측한다. 사본의 `closedResult`에 예측을 쓰고 `closedPrediction`을 증명한다. 첫 검사에서 `done`이 미해결 목표를 보고한다.

```
cp -n exercises/01/C01-CALC.lean MyC01Calc.lean
python3 check_chapter01.py C01-CALC MyC01Calc.lean
```

PowerShell에서는 복사 줄을 새 파일 이름의 `Copy-Item 원본 사본`으로 바꾼다. 수정 후 다시 검사한다. [풀이](chapter-01/index.html#sol-C01-CALC)

:::disclosure
힌트 1 · 축을 먼저 적기

3×1에서 행과 열이 각각 어디로 갈까?
:::

:::disclosure
힌트 2 · 좌표 읽기

새 (0, j)는 원본의 어느 좌표일까?
:::

# 임의의 행렬에서도 성립하는 관계
%%%
tag := "ch01-s4"
%%%

임의의 행렬에서도 전치의 인덱스 관계가 정의로 계산된다. 두 번 전치하면 축 길이가 제자리로 오고, 원소 좌표도 (i, j) → (j, i) → (i, j)로 돌아온다. `cases m`으로 행렬의 필드를 꺼내면 `rfl`로 확인할 수 있다.

```lean
theorem transpose_entry (m : Matrix) (i : Fin m.cols) (j : Fin m.rows) :
    (transpose m).entry i j = m.entry j i := by
  rfl
```

```lean
theorem transpose_twice (m : Matrix) : transpose (transpose m) = m := by
  cases m
  rfl
```

## C01-GOAL · 세 번 전치한 목표 읽기
%%%
tag := "C01-GOAL"
%%%

첫 검사에서 `⊢` 위의 문맥과 뒤의 목표를 읽는다. 임의의 행렬에서 세 번 전치가 한 번과 같음을 증명한다.

```
cp -n exercises/01/C01-GOAL.lean MyC01Goal.lean
python3 check_chapter01.py C01-GOAL MyC01Goal.lean
```

[풀이](chapter-01/index.html#sol-C01-GOAL)

:::disclosure
힌트 1 · 안쪽 쌍 찾기

어떤 두 전치가 같은 행렬에 연속으로 적용되는가?
:::

:::disclosure
힌트 2 · 이미 증명한 등식

transpose\_twice m의 왼쪽이 목표의 어느 항과 일치하는가?
:::

## C01-PROBE · 가짜 전치를 잡는 입력 설계
%%%
tag := "C01-PROBE"
%%%

두 후보를 구별하는 새 입력을 직접 만든다. 첫 입력은 원소가 있는 직사각형이고 두 결과의 모양이 달라야 한다. 둘째 입력은 정사각형이고 모양은 같은 채 적어도 한 원소가 달라야 한다. 서로 바뀌는 좌표 한 쌍을 종이에 표시하고, 각 입력에서 올바른 전치의 모양과 원소를 예측한다.

```
cp -n exercises/01/C01-PROBE.lean MyC01Probe.lean
python3 check_chapter01.py C01-PROBE MyC01Probe.lean
```

사본의 행렬 두 개와 예상 결과를 수정한 뒤 검사기를 다시 실행한다. 검사기는 특정 행렬을 요구하지 않으며 두 후보가 정말 구별되는지와 예측값이 올바른지를 확인한다. [풀이](chapter-01/index.html#sol-C01-PROBE)

:::disclosure
힌트 1 · 축 길이만 써 보기

두 길이가 같을 때와 다를 때 중 어느 쪽에서 모양이 바뀌는가?
:::

:::disclosure
힌트 2 · 대각선 밖 한 쌍을 고르기

서로 바뀌는 두 좌표가 같은 값을 담으면 전치 전후를 어떻게 비교하게 되는가?
:::

## C01-TRANSFER · 네 번 전치하기
%%%
tag := "C01-TRANSFER"
%%%

안쪽을 한 번 재작성한 뒤 남을 목표를 적고, 임의의 행렬에서 전치 네 개가 원본을 돌려줌을 증명한다.

```
cp -n exercises/01/C01-TRANSFER.lean MyC01Transfer.lean
python3 check_chapter01.py C01-TRANSFER MyC01Transfer.lean
```

[풀이](chapter-01/index.html#sol-C01-TRANSFER)

:::disclosure
힌트 1 · 가장 안쪽부터 시작하기

보조정리를 m에 바로 적용할 수 있는 자리를 찾는다.
:::

:::disclosure
힌트 2 · 남은 목표 보기

한 번 재작성한 뒤 전치가 몇 개 남는가?
:::

## C01-WORKSHOP · 자정을 넘는 시계
%%%
tag := "C01-WORKSHOP"
%%%

24시간 시계에서 23시의 두 시간 뒤는 1시다. 사본에서 이 예측의 증명을 완성하자. 제출한 항의 타입은 무엇인가?

`done`에서 멈춘 목표는 `advance 23 2 = 1`이다. 증명을 편집하기 전에 왼쪽 값을 손으로 계산하자.

```
cp -n exercises/01/C01-WORKSHOP.lean My01Workshop.lean
python3 check_exercise.py C01-WORKSHOP My01Workshop.lean
```

첫 검사에서 `unsolved goals`와 `⊢` 오른쪽의 목표를 읽자. [풀이](chapter-01/index.html#sol-C01-WORKSHOP)

:::disclosure
힌트 1 · 명제 읽기

콜론 오른쪽의 등식을 읽자.
:::

:::disclosure
힌트 2 · 양변 계산하기

왼쪽의 나머지를 계산하자. Lean이 양변을 같은 숫자로 줄일 수 있는가?
:::

# 다음 장으로
%%%
tag := "ch01-s5"
%%%

이 장의 계산은 모두 이미 아는 행렬에 적용한 Lean 항이고, `transpose`는 실패하지 않는다. 2장에서는 계산 자체를 값으로 만든다. 리터럴, 이름 붙은 입력, 전치, 덧셈으로 이루어진 식 나무다. 입력 행렬은 나중에 환경이 주므로 입력을 모르는 채로 식을 저장할 수 있다. 평가기는 결과를 계산하고, 덧셈이 서로 다른 두 모양을 받으면 모양 불일치를 보고한다.

# 풀이
%%%
tag := "ch01-solutions"
number := false
%%%

## C01-CALC
%%%
tag := "sol-C01-CALC"
%%%

원본 3×1의 세 행은 \[2\], \[1\], \[0\]이다. 결과는 1×3의 한 행 \[2, 1, 0\]이다.

```lean -keep
def closedResult : (Nat × Nat) × List (List Int) := ((1, 3), [[2, 1, 0]])

theorem closedPrediction : view (transpose column) = closedResult := by
  rfl
```

## C01-GOAL
%%%
tag := "sol-C01-GOAL"
%%%

안쪽 두 전치를 `transpose_twice m`으로 바꾼다. `rw`는 등식의 왼쪽에 맞는 항을 오른쪽으로 바꾼다.

```lean -keep
theorem transpose_three (m : Matrix) :
    transpose (transpose (transpose m)) = transpose m := by
  rw [transpose_twice m]
```

## C01-PROBE
%%%
tag := "sol-C01-PROBE"
%%%

1×2의 행 \[−1, 0\]은 2×1로 바뀐다. 2×2의 예에서는 위치 (0, 1)과 (1, 0)에 서로 다른 수를 놓았으므로 모양이 그대로여도 두 값의 자리가 바뀐다.

```lean -keep
def rectangle : Matrix := ⟨1, 2, fun _ j => Int.ofNat j.val - 1⟩
def square : Matrix := ⟨2, 2, fun i j => Int.ofNat (2 * i.val + j.val)⟩

def rectanglePrediction : (Nat × Nat) × List (List Int) := ((2, 1), [[-1], [0]])
def squarePrediction : (Nat × Nat) × List (List Int) := ((2, 2), [[0, 2], [1, 3]])
```

## C01-TRANSFER
%%%
tag := "sol-C01-TRANSFER"
%%%

안쪽 쌍을 지우면 전치 두 개가 남는다. 같은 보조정리로 그 쌍을 지운다.

```lean -keep
theorem four_transposes (m : Matrix) :
    transpose (transpose (transpose (transpose m))) = m := by
  rw [transpose_twice m, transpose_twice m]
```

## C01-WORKSHOP
%%%
tag := "sol-C01-WORKSHOP"
%%%

양변이 모두 숫자 1로 줄어들므로 `rfl`은 `advance 23 2 = 1` 타입의 항이다.

```lean -keep
def advance (hour steps : Nat) := (hour + steps) % 24

theorem clockWrap : advance 23 2 = 1 := by
  rfl
```

```lean -show
end Chapter01
```
