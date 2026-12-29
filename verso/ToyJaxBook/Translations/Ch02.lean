-- English SHA-256: efe4566d0eddf90d3f929f5c7ed2280ee0c2a22962fe7b1cc698db9db24e697a
-- Terminology SHA-256: 22e0293657b0e7fae5e433698339e9656325f336ad3c5adceb8aef40473f4668
import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Translations.Ch01

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "오류가 있는 평가와 왼쪽 우선" =>
%%%
tag := "ch02"
file := "chapter-02"
%%%

:::chapterGuide
*이 장에서.* 식에 행렬 덧셈을 더하고, 식이 어느 오류를 보고하는지 손으로 정하며, 1장의 식이 값을 그대로 지킴을 식에 대한 귀납으로 증명한다.

*선수 지식.* 0장과 1장.

*이어지는 내용.* 3장은 같은 평가를 규칙으로 적고, 규칙과 평가기가 같은 결과를 냄을 증명한다.
:::

*Lean 4* · [이 장의 Lean 파일](lean/Ch02.html) · [전체 Lean 소스](lean/index.html) · 모듈 `Chapter02` · 실습·과제 5문항 (`C02-PROBE`–`C02-NOERR`)

:::keyTerms
용어 :: 기호 / Lean :: 뜻 :: 첫 등장
결과 :: $`R`, `Result` :: 성공 행렬 `.ok m` 또는 오류 `.error d`를 담는 `Except EvalError Matrix` :: §2.2, §2.4
모양 불일치 :: $`\mathrm{mismatch}(p, q)` :: 덧셈의 왼쪽 모양 $`p`와 오른쪽 모양 $`q`를 순서대로 기록한 오류 `.shapeMismatch p q` :: §2.1–2.2
첫 오류 :: `eval ρ e` :: 왼쪽 피연산자를 먼저 평가하는 규칙 아래 가장 먼저 발생해 보고되는 오류 :: §2.2, §2.4
구조적 귀납 :: `induction u with` :: 잎에서 성질을 보이고 자식 귀납가정으로 각 생성자 단계를 증명하는 원리 :: §2.5
:::

배열 컴파일러는 피연산자의 모양이 맞지 않는 덧셈을 거부하고, 찾아낸 두 모양을 오류 메시지에 적는다. 한 프로그램에 그런 덧셈이 여럿 있어도 실행은 그중 하나에서 멈추고 그 오류를 보고한다. 최적화한 프로그램도 같은 오류를 보고해야 한다.

*덧셈이 실패하면 어느 오류가 식의 결과인가?*

1장의 값 함수가 실패하지 않는 이상화된 인터프리터라면, 이 장의 평가기는 오류로 멈출 수 있는 이상화된 인터프리터다. 식에 덧셈을 더하고, 행렬이나 오류 중 하나인 결과를 정의하고, 덧셈의 왼쪽을 먼저 평가하기로 정한다. 그다음 평가기 `eval`을 Lean으로 쓰고, `eval`이 1장의 식에 예전 값을 준다는 사실을 구조적 귀납으로 증명한다.

:::figureDiagram "ch02-left-first-error"
환경 `ρ_A`에서 `competing = (x + y) + (T(x) + y)`를 평가할 때 왼쪽 우선 `eval`의 첫 오류 단락 전파와 오른쪽 우선 `evalRight`의 대비.
:::

:::table +header
*
  * 비교 기준
  * 전체 평가 (`Chapter01.value`)
  * 왼쪽 우선 오류 평가 (`Chapter02.eval`)
*
  * 반환 타입
  * `Matrix` (모든 식이 항상 행렬 하나를 돌려줌)
  * `Result = Except EvalError Matrix` (`.ok m` 또는 `.error d`)
*
  * 덧셈 `l + r`
  * 1장 부분 언어에는 없음
  * `l`을 먼저 평가하고 `.ok a`이면 `r`을 평가해 `.ok b`일 때 두 축의 모양을 비교
*
  * 덧셈 `l + r`의 교환성
  * 모양이 맞는 행렬끼리는 `Int` 덧셈의 교환법칙으로 성립
  * 실패까지 포함하면 불성립: `D + B`는 `mismatch(3×1, 2×3)`, `B + D`는 `mismatch(2×3, 3×1)`
*
  * 경쟁하는 오류들
  * 발생할 수 없음
  * 왼쪽 우선 순서에서 처음 실패한 덧셈의 첫 오류가 승리 (`(Except.error d).bind k = .error d`)
:::

```lean -show
namespace Chapter02

open Chapter01 (Matrix shape transpose transpose_twice sample column view)
open Chapter01 (scaleMatrix transpose_scale)
```

# 덧셈과 모양 검사의 손계산
%%%
tag := "addition-by-hand"
%%%

정의 1.3의 식 나무에 자식이 둘인 마디 하나를 더한다. 리터럴 $`⟨m⟩`과 변수 $`x`는 잎이고, 전치 $`T(e)`에는 자식이 하나, 덧셈 $`l+r`에는 왼쪽 자식 $`l`과 오른쪽 자식 $`r`이 있다. 1장과 마찬가지로 환경 $`ρ`는 이름마다 행렬을 하나씩 주므로 $`x`를 읽는 일은 언제나 성공한다.

관통 식을 $`E=T(T(x+⟨B⟩))`라 하자. $`A`의 두 행은 $`[−2,−1,0]`, $`[1,2,3]`이고 $`B`의 두 행은 모두 $`[1,1,1]`이다. 환경 $`ρ_A`는 $`x`에 $`A`를 주고 나머지 이름에는 $`D`를 준다. 환경 $`ρ_D`는 $`x`에도 $`D`를 준다. $`D`의 세 행은 $`[2]`, $`[1]`, $`[0]`이다.

먼저 $`ρ_A`에서 안쪽 덧셈을 계산한다. $`A`와 $`B`는 모두 $`2×3`이므로 여섯 좌표에서 각각 더한다. $`(0,1)`에서는 $`A`의 원소 $`−1`과 $`B`의 원소 $`1`을 더해 $`0`을 얻는다. $`(1,2)`에서는 $`3+1=4`다. 여섯 합이 $`S=[[−1,0,1],[2,3,4]]`를 이루고, 두 전치는 이 $`S`에 작용한다.

:::table +header
*
  * 식을 읽는 위치
  * 모양
  * 행을 위에서부터 적은 값
*
  * $`x+⟨B⟩`
  * $`2×3`
  * $`[[−1,0,1],[2,3,4]]`
*
  * $`T(x+⟨B⟩)`
  * $`3×2`
  * $`[[−1,2],[0,3],[1,4]]`
*
  * $`T(T(x+⟨B⟩))`
  * $`2×3`
  * $`[[−1,0,1],[2,3,4]]`
:::

$`(0,1)`의 $`0`은 첫 전치에서 $`(1,0)`으로 옮겨 갔다가 두 번째 전치에서 돌아온다. 덧셈으로 계산한 행렬 $`S`에 정리 1.5 (가)를 쓴 것이다.

$`ρ_D`에서는 두 잎을 모두 읽을 수 있지만 덧셈이 막힌다. $`B`의 $`(1,2)`에 있는 $`1`에 더할 원소가 $`D`에는 없고, $`D`의 $`(2,0)`에 있는 $`0`에 맞출 셋째 행이 $`B`에는 없다. 처음 두 행의 첫째 열은 더할 수 있지만, 그것으로 합 전체의 모양이 정해지지는 않는다. 그래서 두 행렬의 좌표가 같을 때만 더한다.

행 수만 같아서는 부족하다. $`2×1`과 $`2×3`은 행 번호를 모두 공유하지만 오른쪽의 둘째·셋째 열에는 짝이 없다. 열 수만 같아도 부족하다. $`3×3`과 $`2×3`에서는 왼쪽의 셋째 행에 짝이 없다. 두 축이 모두 맞아야 한다.

*정의 2.1 (행렬 덧셈과 모양 검사).* $`a`가 $`r×c`이고 $`b`가 $`r'×c'`이라 하자. $`r=r'`이고 $`c=c'`이면 합 $`a+b`는 $`(a+b)[i,j]=a[i,j]+b[i,j]`인 $`r×c` 행렬이다. 그렇지 않으면 덧셈은 실패하고, 실패는 두 모양 $`r×c`와 $`r'×c'`을 왼쪽부터 기록한다.

다음 절에서 이 실패에 이름을 붙이고 식의 결과 안에 자리를 준다.

# 결과와 오류
%%%
tag := "results-and-errors"
%%%

$`ρ_A`에서 $`E`가 내는 행렬 $`S`는 $`\mathrm{ok}(S)`로 적는다. $`ρ_D`에서 $`E`를 계산할 수 없는 이유는 $`\mathrm{error}(\mathrm{mismatch}(3×1,2×3))`로 적는다.

*정의 2.2 (결과와 오류).* *결과* $`R`은 행렬 $`m`을 담은 $`\mathrm{ok}(m)`이거나 오류 $`d`를 담은 $`\mathrm{error}(d)`다. 오류는 $`\mathrm{mismatch}(p,q)` 하나뿐이고, $`p`는 덧셈의 왼쪽 값의 모양, $`q`는 오른쪽 값의 모양이다.

결과를 쓰면 정의 2.1의 모양 검사는 함수가 된다. $`\mathrm{add}(a,b)`는 두 모양이 같으면 $`\mathrm{ok}(a+b)`이고, 다르면 $`\mathrm{error}(\mathrm{mismatch}(\mathrm{shape}(a),\mathrm{shape}(b)))`다.

쌍의 순서에는 뜻이 있다. $`D+B`의 오류는 $`\mathrm{mismatch}(3×1,2×3)`이고 $`B+D`의 오류는 $`\mathrm{mismatch}(2×3,3×1)`이다. 합이 있을 때는 정수 덧셈의 교환법칙 덕분에 두 변을 바꿔도 같은 행렬이 나온다. 그러나 $`l+r`과 $`r+l`이 언제나 같은 결과를 낸다고 주장하려면 실패하는 경우까지 확인해야 하는데, 위의 두 오류가 이미 이 주장이 거짓임을 보여 준다.

이번에는 실패하는 덧셈이 둘인 식을 보자. $`ρ_A`에서 $`(x+y)+(T(x)+y)`를 생각한다. $`x`는 $`A`, $`y`는 $`D`다. 왼쪽 덧셈만 따로 보면 $`\mathrm{mismatch}(2×3,3×1)`로 실패한다. 오른쪽 덧셈만 따로 보면 $`T(x)`의 값 $`τ(A)`가 $`3×2`이므로 $`\mathrm{mismatch}(3×2,3×1)`로 실패한다. 바깥 덧셈은 두 행렬을 한 번도 받지 못한다. 두 실패 중 어느 것이 식 전체의 결과인지는 모양 검사만으로 정할 수 없다.

이것은 평가 순서로 정한다. 덧셈의 왼쪽을 먼저 평가한다. 왼쪽이 실패하면 그 오류가 결과이고 오른쪽은 평가하지 않는다. 왼쪽이 행렬을 낸 뒤에야 오른쪽을 평가하고, 둘 다 행렬을 낸 뒤에야 모양을 비교한다. 그래서 위 식의 결과는 왼쪽 덧셈의 오류 $`\mathrm{error}(\mathrm{mismatch}(2×3,3×1))`다.

그러므로 실패하는 덧셈이 하는 일은 둘 중 하나다. 자식이 낸 오류를 전달하거나, 두 행렬을 비교해 새 오류를 만든다. $`E`에서는 덧셈의 두 자식이 잎이므로 오류는 덧셈 자신에서 만들어진다. 그 위의 두 전치는 오류를 전달할 뿐이다. 전치는 행렬에만 작용하므로 한 번 기록된 오류의 두 모양은 바뀌지 않는다.

# Lean의 행렬 덧셈
%%%
tag := "addition-in-lean"
%%%

Lean에서는 `Chapter01.Matrix`와 `Chapter01.transpose`를 다시 쓴다. `Expr`에는 1장의 세 형태에 더해 자식이 둘인 생성자 `add`가 있다. 환경은 이번에도 이름에서 행렬로 가는 함수다.

```lean
inductive Expr where
  | lit (matrix : Matrix)
  | var (name : String)
  | trans (child : Expr)
  | add (left right : Expr)
```

```lean
abbrev Env := String → Matrix
```

정의 2.2는 두 선언이 된다. `EvalError`의 생성자 `shapeMismatch`는 모양 두 개를 받고, 모양 하나는 행 수와 열 수의 쌍 `Nat × Nat`이다. 결과의 타입은 `Except EvalError Matrix`다. 이 타입의 두 생성자 `.ok`와 `.error`가 행렬이나 오류를 담고, `Result`는 이 타입의 짧은 이름이다. `deriving Repr, DecidableEq` 줄은 오류를 출력하는 방법과 두 오류가 같은지 판정하는 절차를 Lean이 만들게 한다. `==`가 이 절차를 쓴다.

```lean
inductive EvalError where
  | shapeMismatch (left right : Nat × Nat)
  deriving Repr, DecidableEq
```

```lean
abbrev Result := Except EvalError Matrix
```

같은 좌표끼리 더하려면 Lean에서는 한 단계가 더 필요하다. 왼쪽 행렬의 행 번호는 타입이 `Fin a.rows`인데, 오른쪽 행렬의 원소 함수는 `Fin b.rows`를 기대한다. 증명 `hr : a.rows = b.rows`가 있으면 함수 `Fin.cast hr`가 안의 수를 그대로 둔 채 앞의 타입을 뒤의 타입으로 바꾼다. 그래서 정의 2.1의 합인 `sumMatrix`는 두 등식을 인자로 받는다.

```lean
def sumMatrix (a b : Matrix) (hr : a.rows = b.rows) (hc : a.cols = b.cols) : Matrix :=
  ⟨a.rows, a.cols, fun i j => a.entry i j + b.entry (Fin.cast hr i) (Fin.cast hc j)⟩
```

`addMatrices`는 정의 2.1의 모양 검사를 수행한다. 두 등식은 *의존* `if`로 얻는다. `if hr : c then t else e`에서 갈래 `t`는 증명 `hr : c`를, 갈래 `e`는 증명 `hr : ¬c`를 쓸 수 있다. 행을 먼저 검사하고 이어 열을 검사한다. 두 검사가 모두 성공한 갈래에서만 `Fin.cast`에 필요한 두 증명이 손에 들어온다.

```lean
def addMatrices (left right : Matrix) : Except EvalError Matrix :=
  if hr : left.rows = right.rows then
    if hc : left.cols = right.cols then
      .ok ⟨left.rows, left.cols, fun i j =>
        left.entry i j + right.entry (Fin.cast hr i) (Fin.cast hc j)⟩
    else .error (.shapeMismatch (shape left) (shape right))
  else .error (.shapeMismatch (shape left) (shape right))
```

평가에 관한 증명은 `addMatrices`를 다시 펼치지 않는다. 대신 검사의 두 경우를 한 번 진술해 두고 그것을 쓴다.

*보조정리 2.3 (덧셈의 두 경우).* (가) $`a`와 $`b`의 행 수가 같고 열 수도 같으면 $`\mathrm{add}(a,b)`는 둘의 합을 담은 $`\mathrm{ok}`다. (나) 그렇지 않으면 $`\mathrm{error}(\mathrm{mismatch}(\mathrm{shape}(a),\mathrm{shape}(b)))`다.

(가)에서 보조정리 `dite_eq_left hr`는 조건에 증명 `hr`가 있는 의존 `if`가 첫 갈래와 같다고 말한다. `simp only`가 이것으로 두 번 고쳐 쓰고 `sumMatrix`를 펼치면 양변이 같은 식이 된다.

```lean
theorem addMatrices_ok (a b : Matrix) (hr : a.rows = b.rows) (hc : a.cols = b.cols) :
    addMatrices a b = .ok (sumMatrix a b hr hc) := by
  simp only [addMatrices, dite_eq_left hr, dite_eq_left hc, sumMatrix]
```

(나)의 실패는 두 검사 어느 쪽에서나 나올 수 있다. `by_cases hr`는 행 수가 같은지로 경우를 나눈다. 같으면 가정 `h` 때문에 열 수가 달라야 하고, `dite_eq_right`가 둘째 `if`의 실패 갈래를 고른다. 다르면 첫 `if`에서 이미 실패한다. 두 갈래가 같은 오류를 만들므로 진술에는 어느 검사가 실패했는지가 드러나지 않는다.

```lean
theorem addMatrices_mismatch (a b : Matrix) (h : ¬ (a.rows = b.rows ∧ a.cols = b.cols)) :
    addMatrices a b = .error (.shapeMismatch (shape a) (shape b)) := by
  by_cases hr : a.rows = b.rows
  · have hc : a.cols ≠ b.cols := fun hc => h ⟨hr, hc⟩
    simp only [addMatrices, dite_eq_left hr, dite_eq_right hc]
  · simp only [addMatrices, dite_eq_right hr]
```

# 평가기와 네 등식
%%%
tag := "eval-function"
%%%

이제 §2.2의 평가 순서를 정의로 옮긴다. 마디의 종류마다 등식이 하나씩이다.

*정의 2.4 (첫 오류 평가).* 환경 $`ρ`에서 결과 $`\mathrm{eval}_ρ(e)`를 $`e`에 대한 재귀로 정의한다.

$$`\mathrm{eval}_ρ(⟨m⟩)=\mathrm{ok}(m),\qquad \mathrm{eval}_ρ(x)=\mathrm{ok}(ρ(x))`

전치에서는 $`\mathrm{eval}_ρ(e)=\mathrm{ok}(m)`이면 $`\mathrm{eval}_ρ(T(e))=\mathrm{ok}(τ(m))`이고, $`\mathrm{eval}_ρ(e)=\mathrm{error}(d)`이면 $`\mathrm{eval}_ρ(T(e))=\mathrm{error}(d)`다.

덧셈에서는 (1) $`\mathrm{eval}_ρ(l)=\mathrm{error}(d)`이면 결과는 $`\mathrm{error}(d)`이고, (2) $`\mathrm{eval}_ρ(l)=\mathrm{ok}(a)`이고 $`\mathrm{eval}_ρ(r)=\mathrm{error}(d)`이면 $`\mathrm{error}(d)`이며, (3) 둘이 각각 $`\mathrm{ok}(a)`, $`\mathrm{ok}(b)`이면 $`\mathrm{add}(a,b)`다.

경우 (1)은 $`r`을 보지 않는다. ‘왼쪽 먼저’가 바로 여기에 있다. 각 등식은 자식의 결과만 쓰므로 재귀는 유한한 나무의 잎에 닿고, 모든 식에 결과를 정확히 하나 준다.

Lean의 `eval`은 바깥 생성자에 패턴을 맞춘다. 전치와 덧셈의 경우는 `do` 블록으로 쓴다. `let m ← eval ρ e` 줄은 `eval ρ e`의 결과를 살핀다. `.ok m`이면 행렬 `m`을 들고 블록을 계속하고, `.error d`이면 블록 전체가 `.error d`로 멈춘다. `return`은 행렬을 `.ok`로 감싼다.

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

덧셈 경우의 마지막 줄에는 `return`이 없다. `addMatrices`가 이미 결과를 내기 때문이다. 이것을 다시 `.ok`로 감싸면 행렬이 올 자리에 결과를 넣는 셈이 되어 타입 검사를 통과하지 못한다.

증명에서는 아래 등식으로 네 줄을 가리킨다. 화살표 `←`는 `Except.bind`를 뜻한다. `x.bind f`는 성공 `x`의 행렬을 `f`에 넘기고, 오류 `x`는 `f`를 부르지 않고 그대로 돌려준다. 네 등식 모두 `rfl`로 성립한다. 3장, 4장, 7장이 이 등식들을 이름으로 쓴다.

```lean
theorem eval_lit (ρ : Env) (m : Matrix) : eval ρ (.lit m) = .ok m := rfl

theorem eval_var (ρ : Env) (x : String) : eval ρ (.var x) = .ok (ρ x) := rfl

theorem eval_trans (ρ : Env) (e : Expr) :
    eval ρ (.trans e) = (eval ρ e).bind (fun m => .ok (transpose m)) := rfl

theorem eval_add (ρ : Env) (l r : Expr) :
    eval ρ (.add l r) =
      (eval ρ l).bind fun a => (eval ρ r).bind fun b => addMatrices a b := rfl
```

이제 §2.1의 입력을 적는다. `A`와 `D`는 1장의 `sample`과 `column`이다. `inputs x y`는 이름 `"x"`에 `x`를, 다른 모든 이름에 `y`를 준다.

```lean
def inputs (x y : Matrix) : Env :=
  fun name => if name == "x" then x else y
```

```lean
def A : Matrix := sample
def D : Matrix := column
def B : Matrix := ⟨2, 3, fun _ _ => 1⟩
def S : Matrix := sumMatrix A B rfl rfl

def ρA : Env := inputs A D
def ρD : Env := inputs D D

def sumExpr : Expr := .add (.var "x") (.lit B)
def bigE : Expr := .trans (.trans sumExpr)
```

결과를 수와 비교하기 위해 `observe`는 행렬을 `view`처럼 모양과 행 목록으로 보여 주고, 오류는 그대로 둔다.

```lean
inductive Observation where
  | ok (value : (Nat × Nat) × List (List Int))
  | error (reason : EvalError)
  deriving Repr, DecidableEq

def observe (ρ : Env) (e : Expr) : Observation :=
  match eval ρ e with
  | .ok m => .ok (view m)
  | .error reason => .error reason
```

```lean
def dDB : EvalError := .shapeMismatch (3, 1) (2, 3)
```

$`E`의 두 결과는 `rfl`로 성립한다. 두 `#guard` 줄은 같은 결과를 수로 적은 것이고, 나머지 줄은 입력과 합, 전치를 한 번 한 값을 §2.1의 표와 대조한다. 원소 하나나 모양 하나만 바꿔도 해당 줄이 실패한다.

```lean
example : eval ρA bigE = .ok S := rfl
example : eval ρD bigE = .error dDB := rfl

#guard observe ρA bigE == .ok ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard observe ρD bigE == .error (.shapeMismatch (3, 1) (2, 3))
```

```lean
#guard view A == ((2, 3), [[-2, -1, 0], [1, 2, 3]])
#guard view B == ((2, 3), [[1, 1, 1], [1, 1, 1]])
#guard view D == ((3, 1), [[2], [1], [0]])
#guard view S == ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard observe ρA (.trans sumExpr) == .ok ((3, 2), [[-1, 2], [0, 3], [1, 4]])
```

# 구조적 귀납: 1장의 식은 그대로다
%%%
tag := "earlier-expressions"
%%%

새 평가기가 예전 식의 뜻을 바꾸어서는 안 된다. 덧셈이 없는 식에는 실패할 자리가 없으므로, `eval`은 1장의 값에 성공 표시만 붙여 내야 한다.

정의 1.3의 세 생성자로 만든 식의 집합을 $`L_1`이라 하자. 포함 $`ι:L_1→\mathrm{Expr}`는 마디를 같은 종류의 마디로 옮기고, 전치의 자식은 그 자식의 상으로 옮긴다. Lean에서는 두 식 타입이 서로 다르므로 `embed`가 $`ι`를 구현한다.

```lean
def embed : Chapter01.Expr → Expr
  | .lit m => .lit m
  | .var x => .var x
  | .trans u => .trans (embed u)
```

:::annotatedFormula
$`\mathrm{eval}\ \rho\ (l + r) \;=\; (\mathrm{eval}\ \rho\ l).\mathrm{bind}\ \bigl(\lambda a \Rightarrow (\mathrm{eval}\ \rho\ r).\mathrm{bind}\ (\lambda b \Rightarrow \mathrm{addMatrices}\ a\ b)\bigr)`

*바깥 바인드 (`(eval ρ l).bind ...`)*: 왼쪽 자식 $`l`을 먼저 평가하며, 결과가 `.error d`이면 오른쪽 자식 $`r`을 건드리지 않고 즉시 `.error d`로 멈춘다.

*안쪽 바인드 (`(eval ρ r).bind ...`)*: $`l`이 행렬 `a`로 성공했을 때만 $`r`을 실행하며, $`r`을 평가하는 동안 `a`를 문맥에 남겨 둔다.

*순서 있는 모양 검사 (`addMatrices a b`)*: `a.rows = b.rows ∧ a.cols = b.cols`를 검사하고, 다르면 왼쪽 피연산자 모양을 앞세운 모양 불일치 `(shape a, shape b)`를 기록한다.
:::

*증명 전략.* 정리 2.5에서 `embed u` 위의 `eval`을 `Chapter01.value ρ u`와 연결할 때는 정리 1.5 (나)처럼 식을 행렬 값 하나로 취급하는 지름길이 통하지 않는다. `embed`와 `eval`이 식 나무 `u` 전체를 뿌리에서 잎까지 재귀로 순회하기 때문이다. 따라서 `u : Chapter01.Expr`에 대한 *구조적 귀납*을 사용한다. 이때 증명할 등식 `eval ρ (embed u) = .ok (Chapter01.value ρ u)`는 귀납가정 `ih` 안에 두 가지 사실 — (1) `embed u`가 오류 없이 성공한다는 사실과 (2) `.ok` 안의 행렬이 정확히 `Chapter01.value ρ u`라는 사실 — 을 한꺼번에 담고 있으며, 이 두 부분이 모두 있어야 `.trans u` 갈래에서 `(eval ρ (embed u)).bind ...`가 `.ok`를 통과해 `.ok (transpose (Chapter01.value ρ u))`로 계산된다.

*정리 2.5 (이전 식의 값).* 모든 환경 $`ρ`와 모든 $`u∈L_1`에 대해 $`\mathrm{eval}_ρ(ι(u))=\mathrm{ok}(v_ρ(u))`이다.

정리 1.5 (나)에는 귀납이 필요 없었다. 그 증명은 $`e`의 값을 행렬 하나로만 썼기 때문이다. 여기서는 서로 다른 두 함수가 나무 전체를 따라 양변을 계산하므로, 증명도 나무를 잎까지 따라 내려가야 한다. *구조적 귀납*은 생성자마다 증명해서 모든 $`u∈L_1`에 대한 명제 $`P(u)`를 증명한다. 잎 $`⟨m⟩`과 $`x`에서는 $`P`를 직접 증명한다. $`T(u)`에서는 *귀납가정* $`P(u)`를 써도 되고, 증명할 것은 $`P(T(u))`다. 모든 나무는 잎에서 시작해 전치를 유한 번 붙여 만들어지므로 세 경우가 모든 나무를 덮는다.

_증명._ _경우 $`⟨m⟩`._ $`ι(⟨m⟩)=⟨m⟩`이고 정의 2.4는 $`\mathrm{ok}(m)`을 준다. 정의 1.4가 주는 값은 $`m`이다.

_경우 $`x`._ 양변이 같은 이름을 읽는다. $`\mathrm{ok}(ρ(x))`와 $`ρ(x)`다.

_경우 $`T(u)`._ 귀납가정은 $`\mathrm{eval}_ρ(ι(u))=\mathrm{ok}(v_ρ(u))`이다. $`ι(T(u))=T(ι(u))`이므로 정의 2.4의 전치 등식은 성공 $`\mathrm{ok}(v_ρ(u))`를 받고, 정의 1.4에 의해 다음을 준다.

$$`\mathrm{eval}_ρ(ι(T(u)))=\mathrm{ok}(τ(v_ρ(u)))=\mathrm{ok}(v_ρ(T(u)))`

□

귀납가정은 두 사실을 한꺼번에 준다. 자식이 성공한다는 사실과, 그 행렬이 1장의 값이라는 사실이다. 앞의 것만 있으면 전치가 성공한다는 것은 알아도 어느 행렬로 성공하는지는 모른다.

Lean에서 `induction u with`는 `Chapter01.Expr`의 생성자마다 목표를 하나씩 만든다. 경우 `trans u ih`의 이름 `ih`가 자식 `u`에 대한 귀납가정이다. 증명은 종이 증명의 각 단계에 이름을 붙인 것이다.

```lean
theorem eval_embed (ρ : Env) (u : Chapter01.Expr) :
    eval ρ (embed u) = .ok (Chapter01.value ρ u) := by
  induction u with
  | lit m =>
    rw [Chapter01.value_lit]
    rfl
  | var x =>
    rw [Chapter01.value_var]
    rfl
  | trans u ih =>
    rw [embed, eval_trans, ih, Chapter01.value_trans]
    rfl
```

다음 표는 경우 `trans`의 목표가 네 번의 고쳐 쓰기를 거치며 어떻게 바뀌는지 보인다. Lean은 `.trans u`를 `u.trans`로 적는다. 표에서는 `Except.ok`를 `.ok`로, `Chapter01.value`를 `value`로 줄였다.

:::table +header
*
  * 단계
  * 목표
*
  * 시작
  * `⊢ eval ρ (embed u.trans) = .ok (value ρ u.trans)`
*
  * `embed`
  * `⊢ eval ρ (embed u).trans = .ok (value ρ u.trans)`
*
  * `eval_trans`
  * `⊢ ((eval ρ (embed u)).bind fun m => .ok (transpose m)) = .ok (value ρ u.trans)`
*
  * `ih`
  * `⊢ ((.ok (value ρ u)).bind fun m => .ok (transpose m)) = .ok (value ρ u.trans)`
*
  * `value_trans`
  * `⊢ ((.ok (value ρ u)).bind fun m => .ok (transpose m)) = .ok (transpose (value ρ u))`
:::

`ih`로 고쳐 쓰는 단계가 ‘자식이 예전 값으로 성공한다’는 단계다. 그 뒤에는 `bind`가 성공을 만나므로 `rfl`이 양변을 같은 결과로 계산한다. $`ρ_A`의 $`T(T(x))`에 정리 2.5와 정리 1.5를 함께 쓰면 $`\mathrm{ok}(A)`를 얻는다. $`E`에는 덧셈이 있으므로 정리 2.5는 이 식에 대해 아무것도 말하지 않는다. 정리 2.5에서 덧셈이 없는 식은 실패하지 않는다는 성질도 따라 나온다. 과제 [C02-NOERR](chapter-02/index.html#C02-NOERR)은 이 성질을 스칼라곱이 있는 식으로 넓힌다.

# 더 나아가기
%%%
tag := "ch02-going-further"
%%%

이 장의 본 줄기는 끝났다. 이 절에는 곁가지 셋을 모았다. 원소가 없는 행렬의 덧셈, 부분식을 하나씩 따로 관찰한 결과, 오른쪽을 먼저 읽는 평가기다.

## 원소가 없는 행렬의 덧셈
%%%
tag := "empty-additions"
%%%

모양 검사는 원소가 없어도 두 축을 모두 본다. §1.8의 $`Z_{0×3}`과 $`Z_{0×0}`은 행을 나열하면 둘 다 빈 목록이다. 그래도 $`0×3` 행렬 둘의 합은 모양 $`0×3`으로 성공하고, $`0×3`과 $`0×0`의 합은 열 수가 달라 실패한다.

```lean
def Z03 : Matrix := ⟨0, 3, fun i _ => i.elim0⟩
def Z00 : Matrix := ⟨0, 0, fun i _ => i.elim0⟩

#guard observe ρA (.add (.lit Z03) (.lit Z03)) == .ok ((0, 3), [])
#guard observe ρA (.add (.lit Z03) (.lit Z00)) == .error (.shapeMismatch (0, 3) (0, 0))
```

## 부분식을 하나씩 관찰하기
%%%
tag := "subexpression-observations"
%%%

모든 부분식과 그 결과를 늘어놓은 표는 읽기 쉽고, 평가가 지나간 경로로 읽고 싶어진다. `results ρ e`는 뿌리부터, 자식은 왼쪽부터 부분식을 나열하고 각 부분식에 `observe`를 _따로_ 부른다. 다음은 §2.2의 식 $`(x+y)+(T(x)+y)`인 `competing`을 $`ρ_A`에서 관찰한 것이다.

```lean
def subexpressions (e : Expr) : List Expr :=
  e :: match e with
  | .lit _ | .var _ => []
  | .trans child => subexpressions child
  | .add l r => subexpressions l ++ subexpressions r

def results (ρ : Env) (e : Expr) : List Observation :=
  (subexpressions e).map (observe ρ)

def leftSum : Expr := .add (.var "x") (.var "y")
def rightSum : Expr := .add (.trans (.var "x")) (.var "y")
def competing : Expr := .add leftSum rightSum

#guard observe ρA leftSum == .error (.shapeMismatch (2, 3) (3, 1))
#guard observe ρA rightSum == .error (.shapeMismatch (3, 2) (3, 1))

#guard results ρA competing == [
  .error (.shapeMismatch (2, 3) (3, 1)),
  .error (.shapeMismatch (2, 3) (3, 1)),
  .ok ((2, 3), [[-2, -1, 0], [1, 2, 3]]),
  .ok ((3, 1), [[2], [1], [0]]),
  .error (.shapeMismatch (3, 2) (3, 1)),
  .ok ((3, 2), [[-2, 1], [-1, 2], [0, 3]]),
  .ok ((2, 3), [[-2, -1, 0], [1, 2, 3]]),
  .ok ((3, 1), [[2], [1], [0]])]
```

다섯째 항목은 오른쪽 덧셈의 오류다. `competing`을 평가하면 왼쪽 덧셈에서 멈추므로 이 오류는 계산되지 않는다. 따로 얻은 관찰은 그 부분식이 혼자 무엇을 낼지 보여 줄 뿐, 식 전체를 평가할 때 무슨 일이 있었는지를 보여 주지 않는다.

## 오른쪽 먼저 평가하기
%%%
tag := "right-first-evaluation"
%%%

오른쪽을 먼저 평가하는 언어도 정의할 수 있다. `evalRight`는 `l`을 `a`로 읽기 전에 `r`을 `b`로 읽지만, 마지막 줄은 여전히 `addMatrices a b`다. 평가 순서와 오류 안 쌍의 순서는 서로 독립인 두 결정이다.

```lean
def evalRight (ρ : Env) : Expr → Result
  | .lit m => .ok m
  | .var x => .ok (ρ x)
  | .trans e => do
    let m ← evalRight ρ e
    return transpose m
  | .add l r => do
    let b ← evalRight ρ r
    let a ← evalRight ρ l
    Chapter02.addMatrices a b
```

$`ρ_A`의 `competing`에서 왼쪽 우선 평가는 $`\mathrm{mismatch}(2×3,3×1)`을, 오른쪽 우선 평가는 $`\mathrm{mismatch}(3×2,3×1)`을 보고한다. `orders_differ`의 증명에서 `intro h`는 두 결과가 같다고 가정하고, `cases h`는 서로 다른 두 수 쌍 사이의 등식에 가능한 경우가 없음을 확인한다.

```lean
example : eval ρA competing = .error (.shapeMismatch (2, 3) (3, 1)) := rfl
example : evalRight ρA competing = .error (.shapeMismatch (3, 2) (3, 1)) := rfl

theorem orders_differ : eval ρA competing ≠ evalRight ρA competing := by
  intro h
  cases h
```

반면 $`ρ_D`의 $`E`에서는 덧셈의 두 잎이 모두 성공하므로 두 순서 모두 $`\mathrm{mismatch}(3×1,2×3)`을 낸다. 순서는 두 자식이 서로 다른 오류로 실패할 때만 드러난다. 7장은 오른쪽을 먼저 번역하는 컴파일러에서 같은 구별을 다시 만난다. 거기서는 기계의 덧셈이 두 값까지 맞바꾸므로 $`E`로도 드러난다.

# 요약
%%%
tag := "ch02-summary"
number := false
%%%

이 장의 번호 붙은 정의와 정리:

:::table +header
*
  * 번호
  * 진술
  * Lean 이름
*
  * 정의 2.1
  * 두 축을 모두 검사하는 행렬 덧셈
  * `sumMatrix`, `addMatrices`
*
  * 정의 2.2
  * 결과와 오류
  * `EvalError`, `Result`
*
  * 보조정리 2.3
  * 덧셈의 두 경우: 모양이 같으면 합, 다르면 두 모양의 불일치다.
  * `addMatrices_ok`, `addMatrices_mismatch`
*
  * 정의 2.4
  * 왼쪽을 먼저 보는 첫 오류 평가
  * `eval` (`eval_lit`, `eval_var`, `eval_trans`, `eval_add`)
*
  * 정리 2.5
  * 1장의 식은 예전 값의 성공으로 평가된다.
  * `eval_embed`
:::

이 장에서 쓴 Lean의 구성 요소를 절 순서대로 적었다.

:::table +header
*
  * 구성 요소
  * 하는 일
*
  * `Except ε α`, `.ok`, `.error`
  * `α`를 담은 성공이거나 `ε`를 담은 오류인 값.
*
  * `deriving Repr, DecidableEq`
  * 출력 방법과 같음의 판정 절차를 만든다. `#eval`과 `==`가 쓴다.
*
  * `Fin.cast h`
  * `h : n = m`으로 `Fin n`을 `Fin m`으로 바꾼다. 안의 수는 그대로다.
*
  * `if h : c then … else …`
  * 갈래가 `c`의 증명이나 `¬c`의 증명을 받는 `if`.
*
  * `by_cases h : c`
  * 증명을 `h : c`인 경우와 `h : ¬c`인 경우로 나눈다.
*
  * `do`, `let x ← …`, `return`
  * 성공이면 그 행렬로 계속하고 오류면 멈춘다. `←`는 `Except.bind`다.
*
  * `induction u with`
  * 구조적 귀납. 생성자마다 목표 하나, 자식마다 귀납가정 하나를 준다.
:::

::::proofExercise "칠판 종합 연습 — 오류가 만들어지는 마디와 전달만 하는 마디 구별하기"
환경 $`\rho_D`($`x \mapsto D`, 모양 $`3\times 1`, 리터럴 $`B`의 모양 $`2\times 3`)에서 식 $`F = T((x + \langle B \rangle) + (T(x) + \langle B \rangle))`를 생각하자. (1) `eval ρD F`의 결과, (2) `evalRight ρD F`의 결과, 그리고 (3) 각 실행에서 어느 식 나무 마디가 오류를 *만들고* 어느 마디가 그 오류를 *전달만 하는지* 종이 위에서 구별하라.

1. 왼쪽 우선 평가기 `eval`에서는 바깥 덧셈의 왼쪽 자식 $`x + \langle B \rangle`이 먼저 실행되어 $`D`($`3\times 1`)와 $`B`($`2\times 3`)를 비교하고 모양 불일치 `.error (.shapeMismatch (3, 1) (2, 3))`를 *만든다*. 오른쪽 자식 $`T(x) + \langle B \rangle`은 평가되지 않으며, 바깥 덧셈과 맨 바깥 $`T(\cdot)`는 `.shapeMismatch (3, 1) (2, 3)`을 그대로 *전달만* 한다.
2. 오른쪽 우선 `evalRight`에서는 오른쪽 자식 $`T(x) + \langle B \rangle`이 먼저 실행된다. 그 안의 $`T(x)`가 모양 $`1\times 3`인 행렬 $`\tau(D)`로 성공한 뒤 $`\tau(D)`와 $`B`($`2\times 3`)가 만나 `.error (.shapeMismatch (1, 3) (2, 3))`을 *만들고*, 바깥 덧셈과 바깥 $`T(\cdot)`는 `.shapeMismatch (1, 3) (2, 3)`을 전달만 한다.
3. 따라서 `eval ρD F ≠ evalRight ρD F`다. 이미 만들어진 `EvalError` 오류 위의 바깥 전치 $`T(\cdot)`는 오류 속 모양 쌍을 절대 바꾸지 않지만, 덧셈 아래에 놓인 안쪽 전치 $`T(x)`는 모양 불일치가 만들어지기 *전에* 행렬 모양을 $`3\times 1`에서 $`1\times 3`으로 바꿔 놓기 때문이다.
::::

# 더 읽을거리
%%%
tag := "ch02-further"
number := false
%%%

* David Thrane Christiansen, _Functional Programming in Lean_, Lean 4.33.0으로 검사한 온라인판, §4.3 [「Example: Arithmetic in Monads」](https://lean-lang.org/functional_programming_in_lean/Monads/Example___-Arithmetic-in-Monads/) (2026-12-17 열람). 나눗셈이 실패할 수 있는 정수 식의 평가기를 `Option`으로, 이어서 `Except`로 쓴다. `eval`과 같은 `bind`를 쓴다.
* Benjamin C. Pierce, _Types and Programming Languages_, MIT Press, 2002, 3장 §3.3 「Induction on Terms」. 작은 언어의 항에 대한 구조적 귀납을 다룬다. 정리 2.5의 증명이 기대는 원리다.
* Jeremy Avigad, Leonardo de Moura, Soonho Kong, Sebastian Ullrich, _Theorem Proving in Lean 4_, Lean 4.33.0용 온라인판, §8.3 [「Structural Recursion and Induction」](https://lean-lang.org/theorem_proving_in_lean4/Induction-and-Recursion/#structural-recursion-and-induction) (2026-12-17 열람). `eval` 같은 재귀 정의를 Lean이 받아들이는 방식과 `induction`이 만드는 목표를 설명한다.

# 연습
%%%
tag := "ch02-exercises"
number := false
%%%

문제마다 종이 부분과 Lean 부분이 있고, 시작 파일은 [1장 연습](chapter-01/index.html#ch01-exercises)에서처럼 복사해 확인한다. 오류마다 그 오류를 만든 덧셈과 오류를 전달하기만 한 마디를 구별한다.

## C02-PROBE · 행과 열을 모두 검사해야 하는 이유 ★
%%%
tag := "C02-PROBE"
%%%

왼쪽 값은 언제나 2×3인 `A`다. 오른쪽에 넣을 행렬 둘을 만든다. `rowOnly`는 `A`와 열 수만 같고, `colOnly`는 행 수만 같다. 원소는 자유롭게 고른다. 종이에는 두 값을 같은 좌표에서 어디까지 읽을 수 있는지, 어디부터 원소에 짝이 없는지도 적는다.

Lean에서는 두 행렬을 정의하고, 각 덧셈의 관찰이 주어진 모양 오류라는 `row_mismatch`와 `col_mismatch`를 증명한다.

```
cp -n exercises/02/C02-PROBE.lean MyC02Probe.lean
python3 check_exercise.py C02-PROBE MyC02Probe.lean
```

힌트: `.shapeMismatch`의 둘째 쌍은 오른쪽 값의 모양이다. 그 모양의 행렬을 만들면 되고 원소는 무엇이든 좋다. 두 정리 모두 계산으로 확인되는 등식이다.

[풀이 ↓](chapter-02/index.html#sol-C02-PROBE)

## C02-LEFT · 두 오류 중 첫 오류 ★
%%%
tag := "C02-LEFT"
%%%

`twoErrors`는 $`T(y+x)+(T(x)+y)`이고 `lateError`는 $`(x+x)+(T(x)+y)`다. $`ρ_A`에서 `twoErrors`의 두 안쪽 덧셈은 따로 평가하면 각각 실패한다. `lateError`에서는 왼쪽 합이 성공하고 오른쪽 안쪽 덧셈만 실패한다.

```lean
def twoErrors : Expr := .add (.trans (.add (.var "y") (.var "x"))) rightSum
def lateError : Expr := .add (.add (.var "x") (.var "x")) rightSum
```

종이에서는 두 식을 $`ρ_A`에서 왼쪽부터 평가한다. 보고되는 오류를 만든 덧셈, 모양 검사 없이 그 오류를 전달하기만 한 마디, 평가되지 않는 덧셈을 적는다. Lean에서는 두 오류를 `firstError₁`과 `firstError₂`로 적고, `eval`이 그 오류를 보고한다는 `first₁`과 `first₂`를 증명한다.

```
cp -n exercises/02/C02-LEFT.lean MyC02Left.lean
python3 check_exercise.py C02-LEFT MyC02Left.lean
```

힌트: `twoErrors`의 왼쪽은 전치 안에서 실패한다. 전치가 두 모양의 쌍을 바꾸는가? `lateError`의 왼쪽은 무엇을 내는가?

[풀이 ↓](chapter-02/index.html#sol-C02-LEFT)

## C02-SWAP · 오른쪽 우선 평가와 피연산자 맞바꾸기 ★
%%%
tag := "C02-SWAP"
%%%

§2.6의 오른쪽 우선 평가 `evalRight`로 $`E`와 $`⟨B⟩+x`의 결과를 두 환경에서 구한다. 둘째 식은 `sumExpr`의 피연산자를 맞바꾼 `swapExpr`다. 왼쪽 우선 `eval`은 $`ρ_D`에서 다음 오류를 낸다.

```lean
def swapExpr : Expr := .add (.lit B) (.var "x")
#guard observe ρD swapExpr == .error (.shapeMismatch (2, 3) (3, 1))
```

두 식에서 먼저 평가하는 자식만 바뀔 때 모양 오류의 순서쌍도 바뀌는지 적는다. `competing`과 비교해, 어떤 식에서 왼쪽 우선 평가와 다른 답이 나오는지 한 문장으로 설명한다.

Lean에서는 네 등식과 성공 값 `swapAnswer`를 채운다.

```
cp -n exercises/02/C02-SWAP.lean MyC02Swap.lean
python3 check_exercise.py C02-SWAP MyC02Swap.lean
```

힌트: 네 등식은 모두 계산으로 확인된다. `swapAnswer`의 원소를 직접 적은 새 행렬은 `rfl`로 비교되지 않을 수 있다. `evalRight`가 마지막에 부르는 `addMatrices`가 무엇을 만드는지, `S`를 어떻게 정의했는지 떠올린다.

[풀이 ↓](chapter-02/index.html#sol-C02-SWAP)

# 과제
%%%
tag := "ch02-homework"
number := false
%%%

[1장 과제](chapter-01/index.html#ch01-homework)에서 정의한 `scaleMatrix a m`은 모양을 그대로 두고 모든 원소에 정수 `a`를 곱한다. 이번에는 덧셈과 스칼라곱을 함께 쓰는 언어를 평가한다. 모든 과제가 아래 공용 정의를 쓴다. 새로운 것은 `SExpr`의 마지막 생성자 `scale`과 `seval`의 마지막 등식이다.

```lean
inductive SExpr where
  | lit (m : Matrix)
  | var (x : String)
  | trans (e : SExpr)
  | add (l r : SExpr)
  | scale (a : Int) (e : SExpr)

def seval (ρ : Env) : SExpr → Result
  | .lit m => .ok m
  | .var x => .ok (ρ x)
  | .trans e => do
    let m ← seval ρ e
    return transpose m
  | .add l r => do
    let a ← seval ρ l
    let b ← seval ρ r
    addMatrices a b
  | .scale a e => do
    let m ← seval ρ e
    return scaleMatrix a m

theorem seval_scale (ρ : Env) (a : Int) (e : SExpr) :
    seval ρ (.scale a e) = (seval ρ e).bind (fun m => .ok (scaleMatrix a m)) := rfl
```

## C02-SCALE · 전치와 스칼라곱 ★★
%%%
tag := "C02-SCALE"
%%%

1장 과제에서 증명한 `transpose_scale`은 두 행렬을 비교한다. 이 법칙을 식에 적용한다. 자식이 실패할 때도 두 식이 같은 결과를 내는 이유를 적는다.

Lean에서는 `seval_trans_scale`을 증명한다.

```
cp -n exercises/02/C02-SCALE.lean MyC02Scale.lean
python3 check_exercise.py C02-SCALE MyC02Scale.lean
```

힌트: `simp only [seval]`로 양변의 계산을 펼친 뒤 `seval ρ e`의 결과로 경우를 나눈다. 오류 갈래에서는 양변이 같은 오류로 끝난다. 성공 갈래에는 어떤 행렬 등식이 남는가?

[풀이 ↓](chapter-02/index.html#sol-C02-SCALE)

## C02-NOERR · 덧셈 없는 식은 실패하지 않는다 ★★★
%%%
tag := "C02-NOERR"
%%%

오류를 만드는 것은 덧셈뿐이다. `SAddFree e`는 확장된 식 `e`에 덧셈이 없다는 뜻이다.

```lean
def SAddFree : SExpr → Prop
  | .lit _ | .var _ => True
  | .trans e => SAddFree e
  | .add _ _ => False
  | .scale _ e => SAddFree e
```

종이에서는 $`e`에 덧셈이 없으면 어떤 행렬 $`m`에 대해 $`\mathrm{seval}_ρ(e)=\mathrm{ok}(m)`임을 $`e`에 대한 구조적 귀납으로 증명한다. 잎에는 귀납가정이 없다. 전치와 스칼라곱에서는 귀납가정이 무엇을 주는지, 어떤 행렬을 고르는지 적는다. 덧셈에서는 가정이 `False`이므로 행렬을 고를 필요가 없다. Lean에서는 `seval_no_error`를 증명한다.

```
cp -n exercises/02/C02-NOERR.lean MyC02Noerr.lean
python3 check_exercise.py C02-NOERR MyC02Noerr.lean
```

힌트: `induction e with`로 시작한다. 경우 `trans e ih`에서 가정 `h`는 `SAddFree e`의 증명이기도 하므로 `ih h`가 행렬 하나와 등식 하나를 준다. `obtain`으로 둘을 꺼낸다. 경우 `add`에서 `h`는 `False`의 증명이다.

[풀이 ↓](chapter-02/index.html#sol-C02-NOERR)

# 풀이
%%%
tag := "ch02-solutions"
number := false
%%%

## C02-PROBE
%%%
tag := "sol-C02-PROBE"
%%%

`rowOnly`처럼 행을 하나 더하면 마지막 행의 좌표에 짝이 없다. `colOnly`처럼 열을 둘 빼면 둘째 열부터 짝이 없다. 행만 검사하는 덧셈은 `colOnly`를, 열만 검사하는 덧셈은 `rowOnly`를 놓친다. 원소는 무엇이든 좋다.

```lean -keep
def rowOnly : Matrix := ⟨3, 3, fun _ _ => 0⟩
def colOnly : Matrix := ⟨2, 1, fun _ _ => 0⟩

theorem row_mismatch :
    observe ρA (.add (.lit A) (.lit rowOnly)) =
      .error (.shapeMismatch (2, 3) (3, 3)) := rfl

theorem col_mismatch :
    observe ρA (.add (.lit A) (.lit colOnly)) =
      .error (.shapeMismatch (2, 3) (2, 1)) := rfl
```

## C02-LEFT
%%%
tag := "sol-C02-LEFT"
%%%

`twoErrors`에서는 왼쪽 $`T(y+x)`를 먼저 평가한다. 그 안의 덧셈이 $`D`와 $`A`를 비교해 $`\mathrm{mismatch}(3×1,2×3)`을 만든다. 그 위의 전치는 오류를 그대로 전달한다. 행렬을 받지 않으므로 쌍을 맞바꾸지 않는다. 바깥 덧셈도 오른쪽을 평가하지 않고 오류를 전달하므로, 덧셈 $`T(x)+y`는 평가되지 않는다.

`lateError`에서는 왼쪽 $`x+x`가 $`2×3` 행렬로 성공한다. 다음으로 오른쪽을 평가하고, 그 덧셈이 $`τ(A)`와 $`D`를 비교해 $`\mathrm{mismatch}(3×2,3×1)`을 만든다. 바깥 덧셈은 이 오류를 전달할 뿐 스스로 모양을 비교하지 않는다.

```lean -keep
def firstError₁ : EvalError := .shapeMismatch (3, 1) (2, 3)
def firstError₂ : EvalError := .shapeMismatch (3, 2) (3, 1)

theorem first₁ : eval ρA twoErrors = .error firstError₁ := rfl

theorem first₂ : eval ρA lateError = .error firstError₂ := rfl
```

## C02-SWAP
%%%
tag := "sol-C02-SWAP"
%%%

두 식에서는 어느 쪽을 먼저 읽어도 잎이 성공한다. 같은 두 값의 모양을 원래 피연산자 순서로 비교하므로 오류 쌍은 바뀌지 않는다. 성공하는 환경에서 맞바꾼 합의 원소는 정수 덧셈의 순서만 `S`와 다르므로 서로 같다. `competing`처럼 두 자식이 서로 다른 오류로 실패할 때 평가 순서가 결과에 드러난다. `swapAnswer`를 `S`처럼 `sumMatrix`로 정의하거나 `addMatrices`가 만드는 순서, 곧 `B`의 원소를 먼저 더하는 원소 함수로 정의하면 `rfl`이 양변을 같은 행렬로 계산한다. `A`의 원소를 먼저 더하면 두 원소 함수는 `Int.add_comm`으로만 같으므로 `rfl`은 실패하고, 증명에 `funext`와 `Int.add_comm`이 필요하다.

```lean -keep
theorem order_E_A : evalRight ρA bigE = .ok S := rfl

theorem order_E_D : evalRight ρD bigE = .error (.shapeMismatch (3, 1) (2, 3)) := rfl

def swapAnswer : Matrix := sumMatrix B A rfl rfl

theorem order_swap_A : evalRight ρA swapExpr = .ok swapAnswer := rfl

theorem order_swap_D :
    evalRight ρD swapExpr = .error (.shapeMismatch (2, 3) (3, 1)) := rfl
```

## C02-SCALE
%%%
tag := "sol-C02-SCALE"
%%%

자식이 오류면 바깥 두 연산 모두 행렬을 받지 못하므로 두 식은 같은 오류를 낸다. 성공하면 두 성공 갈래를 펼친 뒤 1장의 좌표 법칙 `transpose_scale`이 남는다.

```lean -keep
theorem seval_trans_scale (ρ : Env) (a : Int) (e : SExpr) :
    seval ρ (.trans (.scale a e)) = seval ρ (.scale a (.trans e)) := by
  simp only [seval]
  cases seval ρ e with
  | ok m => simp only [bind, Except.bind, pure, Except.pure, transpose_scale]
  | error d => rfl
```

## C02-NOERR
%%%
tag := "sol-C02-NOERR"
%%%

리터럴은 $`\mathrm{ok}(m)`을, 변수는 $`\mathrm{ok}(ρ(x))`를 낸다. $`T(e)`에서는 가정 $`h`가 $`e`에도 덧셈이 없다고 말하므로 귀납가정이 $`\mathrm{seval}_ρ(e)=\mathrm{ok}(m)`을 주고, $`T(e)`는 $`\mathrm{ok}(τ(m))`을 낸다. $`a·e`도 $`a·m`으로 같다. 덧셈은 $`h`와 모순이므로 그 경우에는 행렬이 필요 없다. 정리 2.5에서처럼 귀납가정은 성공과 그 행렬을 함께 주어야 한다. $`T(e)`에 고르는 행렬이 $`e`의 행렬로 만들어지기 때문이다.

```lean -keep
theorem seval_no_error (ρ : Env) (e : SExpr) (h : SAddFree e) :
    ∃ m, seval ρ e = .ok m := by
  induction e with
  | lit m => exact ⟨m, rfl⟩
  | var x => exact ⟨ρ x, rfl⟩
  | trans e ih =>
    obtain ⟨m, hm⟩ := ih h
    exact ⟨transpose m, by simp only [seval, hm]; rfl⟩
  | add l r => cases h
  | scale a e ih =>
    obtain ⟨m, hm⟩ := ih h
    exact ⟨scaleMatrix a m, by simp only [seval, hm]; rfl⟩
```

```lean -show
end Chapter02
```
