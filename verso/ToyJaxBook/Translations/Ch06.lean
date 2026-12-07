-- English SHA-256: 5de301942ca9c2464e07551b647abdf7f636ab59c43a076b66ceb5f7fd8295d9
-- Terminology SHA-256: ee0e93a95c0d9c4a5091c7752b9396bad983281a8395d3ab865f0e13aa9b6433
import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Translations.Ch01
import ToyJaxBook.Translations.Ch02
import ToyJaxBook.Translations.Ch04
import ToyJaxBook.Translations.Ch05

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "정확성 정리 합성" =>
%%%
tag := "ch06"
file := "chapter-06"
%%%

*목표.* 이 장을 마치면 다음을 할 수 있다.

* 식을 손으로 컴파일하고, 그 프로그램을 주어진 시작 스택과 후속 코드로 실행했을 때의 최종 스택이나 첫 오류를 예측한다 (C06-PREDICT).
* `compile_correct`가 왜 스택 `s`와 후속 코드 `k`에 대해 양화하는지, 덧셈 경우에 각 자식의 귀납 가설이 어떤 `s`와 `k`를 받는지 설명한다.
* `optimized_correct`로 호출자의 후속 코드를 보존하는 프로그램의 계약을 증명한다 (C06-RESUME).
* `run_append`, `compile_correct`, `fold_value`를 엮어, 실패하는 식 앞에 준비 코드가 있을 때 실행이 무엇을 돌려주는지 증명한다 (C06-WORKSHOP).

이제 Toy JAX에는 두 언어가 있다. 2장의 `Expr` 나무의 의미는 `eval`이 계산하는 값이고, 4장의 `fold_value`는 최적화기가 그 의미를 보존함을 보인다. 5장의 명령 목록의 의미는 `run`이 계산하는 값이고, `run_append`는 두 목록이 어떻게 이어지는지 말한다. 하지만 5장에서는 덧셈 하나에 맞춰 명령열을 손으로 짰다. 임의의 식에서 프로그램을 만들어 주는 것도, 그 프로그램이 식의 의미대로 계산한다고 보장하는 것도 아직 없다.

이 장에서는 컴파일러를 더한다. `compile`은 2장의 식을 하나 받아 그 식을 실행할 명령열을 만든다. `compile_correct`는 환경·스택·후속 코드에 대한 양화 범위를 밝히고, 프로그램이 무엇을 넘기는지 증명한다. 식이 행렬로 평가되면 프로그램은 그 행렬을 스택에 올리고 후속 코드가 거기서 이어 실행되므로, 최종 결과는 후속 코드가 돌려주는 값이다. 평가가 실패하면 후속 코드가 시작되기 전에 그 오류를 `VMError.eval`로 감싸 실행을 멈춘다. 이어서 `optimized_correct`는 귀납을 다시 하지 않고 최적화기를 앞에 붙이며, 과제에서는 증명한 계약을 새 호출 지점에 적용한다. 명령을 적을 때마다 다음 질문에 답해 보자. 이 부분을 실행하고 나면 다음 명령은 어떤 스택에서 출발하는가?

```lean -show
namespace Chapter06

open Chapter01 (Matrix sample column transpose)
open Chapter02 (Expr Env eval addMatrices inputs EvalError)
open Chapter04 (walk cancelPair fold_value)
open Chapter05 (Instr Stack run step run_append observeStack Observation)
```

# 나무를 명령열로 읽기
%%%
tag := "ch06-s1"
%%%

리터럴은 행렬 자체를 가지고 있으므로 `push`에 그 행렬을 담는다. 변수의 값은 실행 시점의 환경이 정하므로 `load`에 이름을 담는다. 전치는 자식을 먼저 컴파일하고 끝에 전치 명령을 붙인다. 덧셈은 왼쪽 자식, 오른쪽 자식, 덧셈 명령 순서다. VM이 피연산자를 꺼낼 때 오른쪽 값이 맨 위에 있게 된다.

```lean
def compile : Expr → List Instr
  | .lit m => [.push m]
  | .var name => [.load name]
  | .trans e => compile e ++ [.transpose]
  | .add l r => compile l ++ compile r ++ [.add]

def doubled : Expr := .add (.trans (.trans (.var "y"))) (.lit column)
```

y가 열 \[\[2\], \[1\], \[0\]\]이라고 하자. `doubled`의 명령을 적은 뒤 4장의 이중 전치 제거로 사라질 명령에 줄을 그어 보자. 스택에는 처음부터 2×3 행렬 `sample`이 있다. 생성된 코드 뒤에 전치 명령 하나를 더 붙이면 마지막 스택은 어떻게 될까?

::::disclosure
최적화한 명령열 따라가기

원래 명령열은 y를 올리고 두 번 전치하는 것으로 시작한다. 최적화하면 앞부분 전체가 load y, push column, add가 된다. load는 sample 위에 y를, push는 y 위에 리터럴을 놓는다. 더하면 sample 위에 3×1 열 \[\[4\], \[2\], \[0\]\]이 남는다. 후속 전치는 합만 행 \[\[4, 2, 0\]\]으로 바꾼다.

```lean (name := trace)
#eval observeStack (run (inputs sample column)
  (compile (Chapter04.walk Chapter04.cancelPair doubled) ++ [.transpose]) [sample])
```

```leanOutput trace
Chapter05.Observation.ok [((1, 3), [[4, 2, 0]]), ((2, 3), [[-2, -1, 0], [1, 2, 3]])]
```
::::

# 어느 자식에서 먼저 실패할까?
%%%
tag := "ch06-s2"
%%%

```lean
def competing : Expr :=
  .add (.add (.var "x") (.var "y")) (.add (.trans (.var "x")) (.var "y"))

def rightFirst : Expr → List Instr
  | .lit m => [.push m]
  | .var name => [.load name]
  | .trans e => rightFirst e ++ [.transpose]
  | .add l r => rightFirst r ++ rightFirst l ++ [.add]
```

x에 2×3인 sample, y에 3×1인 column을 넣자. 두 안쪽 덧셈 모두 실패한다. 각 생성기가 내놓는 첫 세 명령에 표시하고 오류에 들어갈 두 모양을 순서대로 적어 보자. 맨 뒤에 add를 하나 더 붙이면 결과가 달라질까?

::::disclosure
두 실행 대조하기

소스는 x + y부터 계산한다. 컴파일러는 x, y를 차례로 올리고 더하다가 (2×3, 3×1)을 보고한다. 순서를 뒤집은 생성기는 오른쪽 덧셈부터 시작한다. y를 올리고 x를 올린 뒤 x를 전치한다. 다음 add는 3×2 전치 행렬 아래에서 y를 꺼내 (3×1, 3×2)를 보고한다. 두 실행 모두 맨 뒤 add에 도달하지 못한다. 같은 모양끼리 더하는 성공 예에서는 이 차이가 숨을 수 있다.

```lean (name := race)
#eval observeStack (run (inputs sample column) (compile competing ++ [.add]) [])
#eval observeStack (run (inputs sample column) (rightFirst competing ++ [.add]) [])
```

```leanOutput race
Chapter05.Observation.error (Chapter05.VMError.eval (Chapter02.EvalError.shapeMismatch (2, 3) (3, 1)))
```

```leanOutput race
Chapter05.Observation.error (Chapter05.VMError.eval (Chapter02.EvalError.shapeMismatch (3, 1) (3, 2)))
```
::::

# 귀납 가설 강화하기
%%%
tag := "ch06-s3"
%%%

시작 스택과 남은 명령이 모두 비었다고 놓고 정리를 써 보자. 덧셈의 오른쪽 자식은 왼쪽 결과가 스택에 있는 상태에서 시작한다. 왼쪽 자식을 실행할 때는 오른쪽 명령열과 마지막 add까지 남아 있다. 증명을 읽기 전에 두 자식 각각에 필요한 스택과 후속 명령열을 적어 보자.

```lean
theorem compile_correct (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile e ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error err => .error (.eval err) := by
  induction e generalizing s k with
  | lit m => rfl
  | var name => rfl
  | trans e ih =>
    simp only [compile, List.append_assoc, List.cons_append, List.nil_append, ih, eval]
    cases eval ρ e <;> rfl
  | add l r ihL ihR =>
    simp only [compile, List.append_assoc, List.cons_append, List.nil_append, ihL, eval]
    cases eval ρ l with
    | error err => rfl
    | ok a =>
      change run ρ (compile r ++ .add :: k) (a :: s) = _
      rw [ihR]
      cases eval ρ r with
      | error err => rfl
      | ok b =>
        change (do
          let next ← step ρ .add (b :: a :: s)
          run ρ k next) = match addMatrices a b with
            | .ok m => run ρ k (m :: s)
            | .error err => .error (.eval err)
        simp only [step]
        cases addMatrices a b <;> rfl
```

`s`에는 미리 저장한 값들이 있고 `k`는 뒤에 실행할 명령열이다. k가 비었으면 성공 시 s 위에 행렬 딱 하나가 올라간다. 일반적인 k에는 새 스택 전체를 넘기고, k가 스택 부족을 일으키면 그 오류까지 그대로 돌려준다. 소스가 실패하면 VM은 같은 원인을 감싸서 반환하고 k에 들어가기 전에 멈춘다.

s와 k를 일반화하고 식에 대해 귀납한다. 잎에서는 명령 하나를 실행한다. 전치의 자식에는 `.transpose :: k`를 넘긴다. 덧셈에서는 이어 붙이기의 괄호를 옮겨 왼쪽 귀납 가설에 `compile r ++ .add :: k`를 넘긴다. 왼쪽 오류면 이 갈래는 끝난다. 값 a를 얻으면 오른쪽 귀납 가설의 시작 스택은 `a :: s`, 후속 코드는 `.add :: k`다. 오른쪽 오류도 그대로 전파된다. 둘 다 성공하면 VM의 스택은 `b :: a :: s`다. 양쪽이 똑같이 `addMatrices a b`를 호출하므로 이 호출의 성공과 실패를 나누면 증명이 끝난다. 경계마다 다음 코드가 받는 스택은 5장의 순차 실행 법칙이 말하는 그대로다.

# 앞에 최적화 붙이기
%%%
tag := "ch06-s4"
%%%

```lean
theorem optimized_correct (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile (Chapter04.walk Chapter04.cancelPair e) ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error err => .error (.eval err) := by
  rw [compile_correct, Chapter04.fold_value]
```

재작성된 나무에 컴파일 정리를 적용하면 우변은 그 나무의 평가 결과를 검사한다. 4장의 `fold_value`로 그 평가를 원래 식의 평가로 치환한다. 오류도 포함한 등식이므로 전체 파이프라인의 계약을 한 번 더 귀납할 필요 없이 얻는다.

정리의 범위는 이 언어의 모든 식과 모든 환경(이름을 행렬에 대응시키는 전함수), 모든 시작 스택과 후속 코드다. 모양 일치나 빈 스택을 가정하지 않는다. 5장의 run\_append는 순차 실행 법칙을 설명하며, 위 증명에서 실제로 치환에 쓰는 두 정리는 compile\_correct와 fold\_value다.

## C06-PREDICT · 같은 후속 코드에 세 스택 넣기
%%%
tag := "C06-PREDICT"
%%%

x가 sample이고 y가 column일 때 변수 y를 컴파일하고 뒤에 add, transpose를 붙인다. 시작 스택을 맨 위부터 적었을 때 \[column, sample\], \[\], \[sample\]인 세 경우의 최종 관찰을 각각 `saved`, `empty`, `wrongShape`에 채워 보자. 어느 오류가 컴파일된 부분을 지난 뒤에 일어나는가?

```
cp -n exercises/06/C06-PREDICT.lean MyPredict.lean
python3 check_exercise.py C06-PREDICT MyPredict.lean
```

[풀이](chapter-06/index.html#sol-C06-PREDICT)

:::disclosure
힌트 1 · load 직후 그리기

각 시작 스택 맨 위에 y를 올려 보자.
:::

:::disclosure
힌트 2 · 두 값 꺼내기

add에는 모양이 같은 두 번째 값이 필요하다. 성공해야 다음 전치가 실행된다.
:::

## C06-RESUME · 후속 실행을 복구하고 증명하기
%%%
tag := "C06-RESUME"
%%%

시작 파일은 최적화된 식을 컴파일한 뒤 결과를 전치하지만 호출자가 준 명령열을 잃어버린다. 먼저 e가 리터럴 column, s가 \[\], k가 \[add\]일 때 현재 결과와 기대 결과를 각각 예측해 보자. `program`의 명령열이 최적화된 식의 코드, 전치 하나, k 전체 순서가 되도록 고치자. 소스 평가가 성공한 모든 경우에 임의의 스택과 후속 코드에 대해 `resume`을 증명하자.

검사기는 생성된 명령열과 그 실행을 모두 확인한다. 명령열 등식에 별도 논증이 필요한 구현이라면 시작 파일의 선언 형태에 맞춰 `program_code`를 증명하자.

```
cp -n exercises/06/C06-RESUME.lean MyResume.lean
python3 check_exercise.py C06-RESUME MyResume.lean
```

[풀이](chapter-06/index.html#sol-C06-RESUME)

:::disclosure
힌트 1 · 생성된 명령열에서 k 찾기

전치 명령부터 꼬리를 적어 보자. k는 어디에 들어가는가? 후속 명령열을 분기해서 코드를 만들었다면 같은 분기로 `program_code`를 증명해 보자. 실행 증명에서는 그 등식으로 치환할 수 있다.
:::

:::disclosure
힌트 2 · 최적화된 앞부분 드러내기

program을 펼치고 optimized\_correct를 적용하자. 가설 h로 match의 대상을 치환하자.
:::

## C06-WORKSHOP · 오류 처리 경계 증명하기
%%%
tag := "C06-WORKSHOP"
%%%

호출자가 준비 코드, 실패하는 소스 식, 정리용 후속 코드를 차례로 배치한다. 준비 코드가 성공해 prepared 스택을 남겼다는 가정에서, 전체 실행이 원래 소스 오류를 감싸 반환함을 증명하자. 준비 코드가 먼저 실패할 수 있다면 왜 같은 결론을 낼 수 없는가?

첫 목표에 `rw [compile_correct]`를 적용하자. Lean은 컴파일된 앞부분으로 시작하는 run을 찾지 못한다. 현재 run이 맨 먼저 실행하는 코드는 무엇인가? 5장의 순차 실행 법칙과 4장의 평가 보존 정리가 각각 어디에 필요한지 표시하자.

```
cp -n exercises/06/C06-WORKSHOP.lean My06Workshop.lean
python3 check_exercise.py C06-WORKSHOP My06Workshop.lean
```

첫 검사에서 `unsolved goals`와 `⊢` 오른쪽의 목표를 읽자. [풀이](chapter-06/index.html#sol-C06-WORKSHOP)

`pilot/`에서 `lake build Chapter06`을 실행한 뒤 실습한다. 예제는 `lake env lean Chapter06/Start.lean`으로 다시 실행한다. 이제 모든 소스 식에 대해 컴파일러 정리로 평가기, 최적화기, VM의 실행 결과를 연결할 수 있다.

:::disclosure
힌트 1 · 준비 코드 분리하기

5장의 run\_append로 setup 부분을 분리하고 ready로 그 실행 결과를 치환하자.
:::

:::disclosure
힌트 2 · 컴파일 정리 적용하기

준비된 스택에서 컴파일 정리를 적용한다. match 안의 평가 식이 h와 어떻게 다른가?
:::

:::disclosure
힌트 3 · 원래 식의 평가 되찾기

fold\_value로 원래 식의 평가를 되찾으면 h가 오류 갈래를 결정한다.
:::

# 지금까지 만든 것
%%%
tag := "ch06-s5"
%%%

행렬 레코드 하나와 `rfl`로 확인하는 등식에서 시작했다. 이제 작은 검증된 컴파일러의 모든 부품이 갖춰졌다. 2장의 `Expr`와 `eval`은 모양 오류까지 포함해 소스 프로그램의 의미를 정한다. 4장의 최적화기 `walk cancelPair`는 연속한 두 전치를 제거하고, `fold_value`는 최적화기가 모든 결과를 보존함을 증명한다. 5장의 `run`은 명령 목록의 의미를 정하고, `run_append`는 두 목록이 어떻게 이어지는지 말한다. 이 장의 `compile`은 나무를 명령으로 옮긴다.

`compile_correct`는 모든 식, 환경, 시작 스택, 후속 코드에 대해 두 언어를 연결한다. `optimized_correct`는 이 정리를 `fold_value`와 합성하므로, 최적화하고 컴파일하고 실행하는 파이프라인 전체에서 스택 `s` 위의 후속 코드 `k`는 소스 식의 행렬이 `s`에 올라간 상태에서 이어 실행되거나, 소스의 첫 오류가 `VMError.eval`로 감싸여 반환되어 아예 시작되지 않는다. 후속 코드가 비어 있으면 실행은 행렬 하나가 더 올라간 바로 그 스택으로 끝난다. 비어 있지 않은 후속 코드는 `stackUnderflow`처럼 스스로 실패할 수 있다. 그 과정에서 1장의 transpose\_twice가 최적화기를 정당화했고, 3장의 eval\_rebuild에서 처음 쓴 구조적 귀납이 생성자 하나에 대한 논증을 모든 나무로 넓혔다.

# 풀이
%%%
tag := "ch06-solutions"
number := false
%%%

## C06-PREDICT
%%%
tag := "sol-C06-PREDICT"
%%%

세 경우 모두 앞부분은 성공한다. 저장된 값이 두 개면 후속 코드가 첫 값을 소비해 열을 두 배로 만들고 그 합을 sample 위에서 전치한다. 저장된 값이 없으면 add의 피연산자가 하나뿐이다. sample만 저장돼 있으면 add의 왼쪽은 sample, 오른쪽은 column이다.

```lean -keep
def saved : Observation := .ok [((1, 3), [[4, 2, 0]]), Chapter01.view Chapter01.sample]
def empty : Observation := .error (.stackUnderflow 2)
def wrongShape : Observation := .error (.eval (.shapeMismatch (2, 3) (3, 1)))
```

## C06-RESUME
%%%
tag := "sol-C06-RESUME"
%%%

시작 파일은 행 \[\[2, 1, 0\]\] 하나를 돌려준다. 기대한 실행에서 add는 이 행 하나만 받으므로 스택 부족 2를 보고한다. 전체 파이프라인 정리에 전치 명령을 하나 더 붙인 후속 코드를 넘긴다. h로 치환하면 성공 갈래가 선택된다. VM 한 걸음 뒤에는 원래 s 위에 전치한 값이 남는다. 이 구현에서는 정의를 펼치면 명령열 등식이 성립한다. 그 등식으로 치환하면 최적화된 앞부분이 드러난다.

```lean -keep
def program (e : Expr) (k : List Instr) : List Instr :=
  compile (walk cancelPair e) ++ .transpose :: k

theorem program_code (e : Expr) (k : List Instr) :
    program e k = compile (walk cancelPair e) ++ (.transpose :: k) := by
  rfl

theorem resume (ρ : Env) (e : Expr) (m : Matrix) (h : eval ρ e = .ok m)
    (s : Stack) (k : List Instr) :
    run ρ (program e k) s = run ρ k (transpose m :: s) := by
  rw [program_code, optimized_correct, h]
  rfl
```

## C06-WORKSHOP
%%%
tag := "sol-C06-WORKSHOP"
%%%

`run_append`로 준비 코드를 분리하고 `ready`로 치환하면 준비된 스택에서 실행이 이어진다. 이어서 컴파일 정리와 `fold_value`로 match 안의 평가를 `h`로 바꾸면 오류 갈래가 선택된다.

```lean -keep
theorem reject (ρ : Env) (e : Expr) (err : EvalError) (h : eval ρ e = .error err)
    (s prepared : Stack) (setup k : List Instr)
    (ready : run ρ setup s = .ok prepared) :
    run ρ (setup ++ (compile (walk cancelPair e) ++ k)) s = .error (.eval err) := by
  rw [run_append, ready]
  change run ρ (compile (walk cancelPair e) ++ k) prepared = _
  rw [compile_correct, fold_value, h]
```

```lean -show
end Chapter06
```
