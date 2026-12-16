-- English SHA-256: a226e1f104bba211ad6bd27851cfb006bb6ca4209dc205f520c26b60dcfc7814
-- Terminology SHA-256: 645c583e91b21c4454334d79ce6f915d7437b45160805332ce0d23b4528a4735
import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Translations.Ch01

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "첫 오류의 평가" =>
%%%
tag := "ch02"
file := "chapter-02"
%%%

:::chapterGuide
*이 장에서.* 행렬 덧셈으로 식을 확장하고, 실패한 덧셈의 첫 오류를 평가기 `eval`에 기록한 뒤, 구조적 귀납으로 `eval`이 1장 식의 값을 그대로 지킴을 증명한다.

*선수 지식.* 1장의 행렬·모양·전치와 `rfl`, `rw`를 이용한 등식 증명.

*이어지는 내용.* 3장은 같은 평가를 여덟 가지 규칙으로 적고 규칙과 `eval`이 같은 결과를 냄을 증명한다.
:::

*Lean 4* · [ToyJaxBook.Core.Ch02](lean/Ch02.html) (오류와 평가) · [전체 Lean 소스](lean/index.html)

1장에서 전치를 두 번 한 $`T(T(x))`에 $`x=A`를 넣으면 $`A`가 돌아왔다. 이번에는 그 자리에 덧셈을 넣어 $`T(T(x+⟨B⟩))`를 만든다. $`B`가 $`A`와 같은 모양이면 안쪽에서 합을 구할 수 있다. $`x`에 열벡터 $`D`를 넣어서 행과 열이 모두 어긋나면 바깥 전치는 무엇을 받는가? 더 큰 식의 양쪽에서 서로 다른 오류가 난다면 어느 쪽이 식 전체의 결과인가?

```lean -show
namespace Chapter02

open Chapter01 (Matrix shape transpose transpose_twice sample column view)
open Chapter01 (scaleMatrix transpose_scale)
```

# 덧셈과 모양 검사의 손계산
%%%
tag := "addition-by-hand"
%%%

정의 1.1의 식 나무에 두 자식을 가진 마디 하나를 더한다. 리터럴 $`⟨m⟩`과 변수 $`x`는 잎이고, 전치 $`T(e)`에는 자식 하나, 덧셈 $`l+r`에는 왼쪽 자식 $`l`과 오른쪽 자식 $`r`이 있다. 괄호는 이 나무를 적기 위한 표기다. 환경 $`ρ`는 1장과 마찬가지로 이름마다 행렬을 하나씩 주므로 $`x`를 읽는 일 자체는 언제나 성공한다.

관통 식을 $`E=T(T(x+⟨B⟩))`라 하자. $`A`의 두 행은 $`[−2,−1,0]`, $`[1,2,3]`이고 $`B`의 두 행은 모두 $`[1,1,1]`이다. 환경 $`ρ_A`는 $`x`에 $`A`를 주고, 나머지 이름에는 $`D`를 준다. 환경 $`ρ_D`는 $`x`에도 $`D`를 준다. $`D`의 세 행은 $`[2]`, $`[1]`, $`[0]`이다. $`⟨B⟩`의 값은 환경에 관계없이 $`B`다.

먼저 $`ρ_A`에서 안쪽 덧셈을 계산한다. $`A`와 $`B`는 모두 $`2×3`이다. 첫째 행 둘째 열의 좌표는 $`(0,1)`이다. 거기서 $`A`의 원소 $`−1`과 $`B`의 원소 $`1`을 더해 $`0`을 얻는다. 둘째 행 셋째 열에서는 $`3+1=4`이다. 여섯 자리에 같은 계산을 하면 $`S=[[−1,0,1],[2,3,4]]`가 된다.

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

정의 1.2의 전치에서 행과 열을 맞바꾼다. 방금 더한 $`0`은 첫 전치에서 $`(1,0)`으로 옮겨 가고 두 번째 전치에서 $`(0,1)`로 되돌아온다. 여섯 원소를 다시 써도 두 번째 전치가 $`S`를 돌려준다. 정리 1.3에서 두 번 전치를 지울 수 있었던 그 행렬 법칙을 이번에는 _합을 이미 구한 뒤_에 쓴 셈이다.

$`ρ_D`에서는 두 잎을 읽을 수 있어도 그다음 계산이 막힌다. $`D`의 둘째 행 셋째 열 $`(1,2)`은 존재하지 않는다. $`B`의 같은 자리에 있는 $`1`과 무엇을 더할지 정할 수 없다. 반대로 $`D`의 셋째 행 첫째 열 $`(2,0)`에는 $`0`이 있지만 $`B`에 셋째 행은 없다. 처음 두 행의 첫째 열에서 합을 일부 구할 수 있다는 사실은 전체 합의 모양을 정해 주지 않는다. 여기서는 두 입력이 _같은_ 좌표 범위를 가질 때 두 행렬을 더하기로 한다.

행만 같아도 부족하다. 예를 들어 $`2×1`과 $`2×3`의 행 번호는 고를 수 있지만, 오른쪽의 둘째 열에 짝이 없다. 열만 같아도 부족하다. $`3×3`과 $`2×3`의 열 번호는 고를 수 있지만, 왼쪽의 셋째 행에 짝이 없다. 원소가 없는 경우에도 두 조건을 검사한다. $`0×3`과 $`0×0`은 모두 행을 나열하면 빈 목록이지만 전치하면 하나는 3×0이고 다른 하나는 0×0이다. 0×3 행렬끼리 더하면 0×3으로 성공하고, 0×3과 0×0을 더하면 열이 달라 실패한다. 식의 모양은 유효한 원소 좌표의 목록과 별개로 두 축을 가진다.

일반적으로 $`a`와 $`b`의 행 수와 열 수가 각각 같을 때 $`a+b`의 모양은 둘의 공통 모양이고, $`(i,j)`의 원소는 $`a[i,j]+b[i,j]`이다. 행이나 열 중 하나라도 어긋나면 이 연산은 두 모양을 기록한 오류를 낸다. 이제 그 오류를 식 전체의 결과로 적을 방법이 필요하다.

# 결과와 오류
%%%
tag := "results-and-errors"
%%%

$`ρ_A`에서 $`E`가 끝났을 때 얻은 행렬 $`S`는 $`\mathrm{ok}(S)`로, $`ρ_D`에서 $`E`를 계산할 수 없었던 이유는 $`\mathrm{error}(\mathrm{mismatch}(3×1,2×3))`로 적는다. 행렬 값과 오류를 통틀어 _결과_라 부르고 $`R`로 쓴다. 일반적인 오류 $`\mathrm{mismatch}(p,q)`에서 $`p`는 왼쪽 값의 모양이고 $`q`는 오른쪽 값의 모양이다. 전치는 성공한 행렬에만 적용되므로 오류 안에 이미 기록된 두 모양은 바뀌지 않는다.

모양을 순서대로 기록하면 $`D+B`와 $`B+D`의 오류를 구별할 수 있다. 전자는 $`(3×1,2×3)`이고 후자는 $`(2×3,3×1)`이다. 합을 구할 수 있는 경우에 정수 덧셈의 순서를 바꾸어도 원소가 같은 것과 별개의 사실이다. 왼쪽과 오른쪽을 바꿔 쓴 식이 모든 환경에서 같은 결과를 준다고 주장하려면 실패의 경우도 확인해야 한다.

안쪽 덧셈이 두 개인 식을 보자. $`ρ_A`에서 $`(x+y)+(T(x)+y)`의 $`x`는 $`A`, $`y`는 $`D`다. 왼쪽 덧셈을 따로 보면 $`(2×3,3×1)`에서 실패한다. 오른쪽 덧셈을 따로 보면 $`T(x)`의 값 $`τ(A)`가 $`3×2`이므로 $`(3×2,3×1)`에서 실패한다. 바깥 덧셈에 두 행렬이 들어오는 경우는 없다. 두 실패 중 어느 것을 식 전체의 결과로 쓸지는 모양 검사만으로 정할 수 없다.

이 언어에서는 왼쪽을 먼저 평가한다. 왼쪽이 실패하면 그 오류를 결과로 삼는다. 왼쪽이 행렬을 낸 뒤에야 오른쪽을 평가한다. 오른쪽도 행렬을 내면 두 모양을 비교한다. 그래서 방금 식의 결과는 왼쪽 덧셈에서 나온 $`\mathrm{error}(\mathrm{mismatch}(2×3,3×1))`다. $`E`의 안쪽 덧셈에서는 양쪽이 잎이어서 모두 행렬을 내고, 두 모양을 비교하는 마지막 단계에서 처음 실패한다. 같은 ‘덧셈 오류’라는 말이 자식의 오류를 전달하는 일과 두 값을 검사해 새 오류를 만드는 일을 가리킬 수 있다.

# Lean의 행렬 덧셈
%%%
tag := "addition-in-lean"
%%%

Lean에서는 `Chapter01.Matrix`와 `Chapter01.transpose`를 그대로 쓴다. `Chapter02.Expr`에는 1장과 같은 세 가지 모양에 더해 두 식을 받는 생성자 `add`가 있다. `Chapter02.Env`도 이름에서 행렬로 가는 함수다. 세 생성자만 쓰던 식을 이 네 생성자의 식으로 가져오는 일은 §2.5에서 다룬다.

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

`EvalError`의 `shapeMismatch`는 자연수 두 개로 이루어진 모양을 두 벌 받는다. `Nat × Nat` 한 벌이 행과 열을 이 순서로 담는다. 결과의 타입은 성공과 오류를 선택할 수 있는 `Except EvalError Matrix`이고, 1장에서 환경에 이름을 붙인 것처럼, 여기서도 `abbrev`로 같은 타입에 짧은 이름 `Result`를 붙인다. `.ok`와 `.error`는 `Except`의 두 생성자다. `deriving`은 오류를 출력할 표현과 오류 두 개가 같은지를 판정하는 절차를 Lean에 만들도록 요청한다.

```lean
inductive EvalError where
  | shapeMismatch (left right : Nat × Nat)
  deriving Repr, DecidableEq
```

```lean
abbrev Result := Except EvalError Matrix
```

같은 모양의 두 행렬을 더할 때 좌표의 타입도 맞춰야 한다. 왼쪽 값의 행을 가리키는 `i : Fin a.rows`에는 `i`가 `a.rows`보다 작다는 정보가 들어 있다. 오른쪽 원소 함수에는 `Fin b.rows`가 필요하다. 행 수의 등식 `hr : a.rows = b.rows`를 가진 뒤에는 `Fin.cast hr i`로 주소의 자연수 부분을 그대로 둔 채 범위의 타입을 바꿀 수 있다. 열에 대해서도 `hc`와 `Fin.cast hc j`를 쓴다. 같은 좌표의 합을 만드는 `sumMatrix`가 두 증거를 받는 이유다.

```lean
def sumMatrix (a b : Matrix) (hr : a.rows = b.rows) (hc : a.cols = b.cols) : Matrix :=
  ⟨a.rows, a.cols, fun i j => a.entry i j + b.entry (Fin.cast hr i) (Fin.cast hc j)⟩
```

합을 실제로 계산하는 `addMatrices`는 행을 먼저, 이어 열을 확인한다. 일반적인 `if`와 달리 `if hr : …`의 성공 갈래에서는 검사 조건이 참이었다는 이름 있는 증거 `hr`를 쓸 수 있다. 두 검사 모두 참이 되는 곳에서야 필요한 두 `Fin.cast`를 쓸 수 있다.

```lean
def addMatrices (left right : Matrix) : Except EvalError Matrix :=
  if hr : left.rows = right.rows then
    if hc : left.cols = right.cols then
      .ok ⟨left.rows, left.cols, fun i j =>
        left.entry i j + right.entry (Fin.cast hr i) (Fin.cast hc j)⟩
    else .error (.shapeMismatch (shape left) (shape right))
  else .error (.shapeMismatch (shape left) (shape right))
```

`addMatrices_ok`는 두 검사에 들어갈 증거를 이미 알고 있을 때의 등식이다. `simp only`에 쓸 등식만 주면 `addMatrices`를 펼치고 `dite_eq_left`로 두 `if`의 성공 갈래를 고른다. 결과 안의 구조체는 `sumMatrix`를 펼친 것과 같다. 행이 다르면 첫 검사에서, 행은 같지만 열이 다르면 둘째 검사에서 오류가 나오며, `addMatrices_mismatch`는 그 두 경우의 오류가 같은 식으로 적힌다는 사실이다.

```lean
theorem addMatrices_ok (a b : Matrix) (hr : a.rows = b.rows) (hc : a.cols = b.cols) :
    addMatrices a b = .ok (sumMatrix a b hr hc) := by
  simp only [addMatrices, dite_eq_left hr, dite_eq_left hc, sumMatrix]
```

:::disclosure
`addMatrices_mismatch`의 Lean 증명

`by_cases hr`로 행 수가 같은지 나눈다. 행이 같으면 가정 `h`에서 열이 다르다는 `hc`를 얻고, `dite_eq_right`로 둘째 `if`의 실패 갈래를 고른다. 행이 다르면 첫 `if`의 실패 갈래로 바로 간다.

```lean
theorem addMatrices_mismatch (a b : Matrix) (h : ¬ (a.rows = b.rows ∧ a.cols = b.cols)) :
    addMatrices a b = .error (.shapeMismatch (shape a) (shape b)) := by
  by_cases hr : a.rows = b.rows
  · have hc : a.cols ≠ b.cols := fun hc => h ⟨hr, hc⟩
    simp only [addMatrices, dite_eq_left hr, dite_eq_right hc]
  · simp only [addMatrices, dite_eq_right hr]
```
:::

# 평가 함수
%%%
tag := "eval-function"
%%%

평가 함수 `eval`은 식의 바깥 생성자에 패턴을 맞춰 결과를 계산한다. 전치와 덧셈의 재귀 호출은 항상 입력보다 작은 자식 식을 받는다. 유한한 식 나무를 따라 내려가므로 반복 횟수를 따로 주지 않아도 모든 입력에 결과를 정할 수 있다.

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

`do` 블록 안의 `let left ← eval ρ l`은 `eval ρ l`의 결과를 살핀다. `.ok left`가 나오면 행렬 `left`를 받아 다음 줄로 가고, `.error d`가 나오면 블록의 결과가 곧 `.error d`다. `return`은 안에서 얻은 행렬을 `.ok`로 감싼다. 덧셈 블록의 마지막 줄 `addMatrices left right`는 이미 `Except` 결과를 돌려주므로 그대로 둔다. 이를 다시 성공으로 감싸면 모양 검사 오류까지 성공 안에 넣는 셈이 된다.

아래 네 등식은 평가 함수의 각 패턴에서 읽은 계산식을 꺼내 재사용할 수 있게 이름을 붙인 것이다. `bind`에는 앞 결과가 성공했을 때의 뒷계산을 함수로 준다. 앞 결과가 오류라면 그 함수를 부르지 않고 오류를 반환한다. `eval_add`의 두 `bind`는 3장의 두 전파 규칙이 필요한 전제와 맞아떨어진다. 4장과 7장에서도 같은 네 등식을 쓴다.

```lean
theorem eval_lit (ρ : Env) (m : Matrix) : eval ρ (.lit m) = .ok m := rfl

theorem eval_var (ρ : Env) (x : String) : eval ρ (.var x) = .ok (ρ x) := rfl

theorem eval_trans (ρ : Env) (e : Expr) :
    eval ρ (.trans e) = (eval ρ e).bind (fun m => .ok (transpose m)) := rfl

theorem eval_add (ρ : Env) (l r : Expr) :
    eval ρ (.add l r) =
      (eval ρ l).bind fun a => (eval ρ r).bind fun b => addMatrices a b := rfl
```

§2.1의 입력을 Lean으로 적어 보자. `A`와 `D`는 1장의 `sample`과 `column`이고, `S`는 두 축이 같다는 증거를 주어 얻은 행렬이다. 두 환경 모두 `"x"` 이외의 이름에는 `D`를 준다. `inputs x y`는 이름 `"x"`에 `x`를, 다른 모든 이름에 `y`를 주는 환경이다.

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

같은 입력을 실행하면 `eval`의 두 결과를 `rfl`로 얻을 수 있다. 두 전치를 수행한 뒤의 레코드가 `S`와 같은 값으로 계산되기 때문이다. `observe`는 행렬을 모양과 원소 목록이 함께 있는 값으로 보여 주고, 오류는 그대로 보여 준다. `#guard`로 적은 두 줄은 관찰을 기대한 수치와 비교한다. 한쪽 행이나 오류의 모양을 바꾸어 적으면 검사가 실패한다.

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

```lean
example : eval ρA bigE = .ok S := rfl
example : eval ρD bigE = .error dDB := rfl

#guard observe ρA bigE == .ok ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard observe ρD bigE == .error (.shapeMismatch (3, 1) (2, 3))
```

:::disclosure
§2.1의 손계산을 Lean으로 확인하기

`view`로 세 입력과 합 `S`의 모양과 행을 확인하고, 첫 전치를 마친 $`3×2` 값도 표와 대조한다. 원소가 없는 두 행렬 `Z03`과 `Z00`은 행을 나열하면 둘 다 빈 목록이지만, 0×3끼리의 합은 성공하고 0×3과 0×0의 합은 열이 달라 실패한다.

```lean
#guard view A == ((2, 3), [[-2, -1, 0], [1, 2, 3]])
#guard view B == ((2, 3), [[1, 1, 1], [1, 1, 1]])
#guard view D == ((3, 1), [[2], [1], [0]])
#guard view S == ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard observe ρA (.trans sumExpr) == .ok ((3, 2), [[-1, 2], [0, 3], [1, 4]])

def Z03 : Matrix := ⟨0, 3, fun i _ => i.elim0⟩
def Z00 : Matrix := ⟨0, 0, fun i _ => i.elim0⟩

#guard observe ρA (.add (.lit Z03) (.lit Z03)) == .ok ((0, 3), [])
#guard observe ρA (.add (.lit Z03) (.lit Z00)) == .error (.shapeMismatch (0, 3) (0, 0))
```
:::

# 1장의 식은 그대로인가
%%%
tag := "earlier-expressions"
%%%

앞 장에서 $`ρ`의 모든 변수는 값을 갖고 전치는 항상 행렬을 돌려주었다. 오류를 허용하는 평가기로 바꾼 뒤에 $`T(T(x))`를 다시 읽으면 결과가 어떻게 되는가? `eval`은 1장과 같은 행렬을 내고 거기에 성공 표시만 붙여야 한다. 새 식에서 덧셈을 만나지 않는다면 실패할 자리가 없고, 리터럴·변수·전치의 계산이 1장의 값과 같은 행렬을 만들기 때문이다.

정의 1.1의 세 생성자로 만든 식들의 집합을 $`L_1`이라 하자. 포함 $`ι:L_1→\mathrm{Expr}`는 그 세 가지 마디를 새 식의 같은 마디로 옮긴다. 전치 안에서는 자식부터 옮긴다. 예컨대 $`ι(T(T(x)))`는 2장 식으로 읽은 $`T(T(x))`다. Lean에서는 두 타입이 구별되므로 `embed`가 이 포함을 직접 구현한다.

```lean
def embed : Chapter01.Expr → Expr
  | .lit m => .lit m
  | .var x => .var x
  | .trans u => .trans (embed u)
```

1장의 값 함수는 `Chapter01.value`이며 그 결과의 타입이 `Matrix`이다. `eval`의 결과 타입은 `Except EvalError Matrix`이므로 두 함수를 비교할 때 1장의 값에 `.ok`를 붙인다.

*정리 2.1 (이전 식의 값).* 모든 환경 $`ρ`와 1장의 식 $`u∈L_1`에 대해 $`\mathrm{eval}\ ρ\ (ι(u))=\mathrm{ok}(v_ρ(u))`이다.

*경우 리터럴.* $`ι(⟨m⟩)`은 같은 $`m`을 담은 리터럴이다. 리터럴의 평가 등식으로 결과는 $`\mathrm{ok}(m)`이고, 정의 1.2의 값이 $`m`이므로 결론을 얻는다.

*경우 변수.* $`ι(x)`는 같은 이름 $`x`를 읽는다. 새 평가 함수는 $`\mathrm{ok}(ρ(x))`를 내며, 이전 값 함수는 $`ρ(x)`를 낸다.

*경우 전치.* 자식 $`u`에 대한 귀납가정은 $`\mathrm{eval}\ ρ\ (ι(u))=\mathrm{ok}(v_ρ(u))`이다. 이 등식을 전치의 평가 등식에서 자식 결과 자리에 넣는다. 성공한 행렬을 받으므로 전치의 결과는 $`\mathrm{ok}(τ(v_ρ(u)))`다. 정의 1.2에 의해 이 값은 $`\mathrm{ok}(v_ρ(T(u)))`이다. 전치하는 행렬이 같은 이유는 귀납가정이 _성공_과 _1장의 행렬 값_을 한꺼번에 준 데 있다.

Lean 증명의 세 가지에서 `value_lit`, `value_var`, `value_trans`는 앞 장에서 가져온 등식이다. 전치 가지에서는 `embed`를 펼치면 바깥 식에 `eval_trans`가 적용되고, `ih`가 그 안쪽 계산을 성공으로 고친다. 마지막에는 `Except.bind`의 성공 갈래와 1장 전치의 값이 맞아떨어진다.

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
    simp only [embed, eval_trans, ih, Chapter01.value_trans, Except.bind]
```

따라서 $`ρ_A`의 $`T(T(x))`에 정리 2.1과 정리 1.3을 차례로 쓰면 $`\mathrm{ok}(A)`를 얻는다. $`T(T(x+⟨B⟩))`은 새 덧셈이 들어 있으므로 그 방식으로 `eval`의 결과를 추론할 수 없다. 그 식에는 §3.2의 성공·실패 유도가 필요하다.

# 오른쪽 먼저 평가하기
%%%
tag := "right-first-evaluation"
%%%

눈으로 보기 쉬운 부분식 관찰 표를 실행 순서로 읽기 쉽다. `results ρ e`는 뿌리 식부터 부분식을 나열하고, 목록에 있던 식마다 `observe`를 _별개로_ 호출한다. 다음 표는 $`ρ_A`에서 $`(x+y)+(T(x)+y)`를 관찰한 결과다. 두 번 나오는 이름은 나무의 각 위치에서 따로 적었다.

:::table +header
*
  * 관찰한 부분식
  * 그 식만 평가한 결과
*
  * $`(x+y)+(T(x)+y)`
  * $`\mathrm{error}(\mathrm{mismatch}(2×3,3×1))`
*
  * $`x+y`
  * $`\mathrm{error}(\mathrm{mismatch}(2×3,3×1))`
*
  * 왼쪽 합의 $`x`, $`y`
  * 차례로 $`\mathrm{ok}(A)`, $`\mathrm{ok}(D)`
*
  * $`T(x)+y`
  * $`\mathrm{error}(\mathrm{mismatch}(3×2,3×1))`
*
  * $`T(x)`, 그 안의 $`x`, 오른쪽 합의 $`y`
  * 차례로 $`\mathrm{ok}(τ(A))`, $`\mathrm{ok}(A)`, $`\mathrm{ok}(D)`
:::

왼쪽 합의 실패를 전체로 전달하는 유도의 마지막 규칙은 _L-err_다. 그 위에는 $`x+y`의 실패 유도만 있다. 표에는 그보다 더 많은 식이 등장한다. 예를 들어 오른쪽 합의 실패는 그 식을 별개로 주었을 때 얻은 관찰이다. 아래에서 `subexpressions`는 부분식을 그 순서로 나열하고, 표의 식에는 `competing`이라는 이름을 붙인다. Lean에서도 다음 목록 전체를 검산할 수 있는데, 목록의 첫 원소와 다섯째 원소가 서로 다른 모양 쌍을 가진 오류임에 주목하자.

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

오른쪽부터 평가하는 언어도 정할 수 있다. 그 경우 오른쪽이 실패하면 왼쪽 전제 없이 그 오류를 전달하고, 왼쪽의 실패를 보고하려면 오른쪽 성공을 요구한다. 양쪽이 성공한 뒤의 모양 쌍은 여전히 왼쪽 값, 오른쪽 값 순이다. 이 두 결정은 독립적이다. 평가 순서를 바꾼다고 해서 덧셈의 왼쪽과 오른쪽 값을 맞바꿀 필요는 없다.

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

위 함수에서는 오른쪽을 먼저 읽어 `b`에 넣어도 마지막 줄은 `addMatrices a b`다. $`ρ_A`에서 왼쪽 우선으로 하면 $`(2×3,3×1)`, 오른쪽 우선으로 하면 $`(3×2,3×1)`이 나온다. `orders_differ`를 증명하려고 `intro h`로 두 결과가 같다는 가정을 받으면, `cases h`가 두 서로 다른 자연수 쌍의 등식에서 가능한 경우가 없음을 확인한다.

```lean
example : eval ρA competing = .error (.shapeMismatch (2, 3) (3, 1)) := rfl
example : evalRight ρA competing = .error (.shapeMismatch (3, 2) (3, 1)) := rfl

theorem orders_differ : eval ρA competing ≠ evalRight ρA competing := by
  intro h
  cases h
```

7장의 후보 `rightFirst`에도 같은 식을 주면 오른쪽 합 $`T(x)+y`부터 번역한다. 그 안에서도 오른쪽의 $`y`를 먼저 쌓고 다음에 $`T(x)`를 쌓으므로 첫 덧셈 직전의 스택은 위에서부터 $`τ(A),D` 순이다. 기계의 `add`는 맨 위를 오른쪽 값, 그 아래를 왼쪽 값으로 읽어 $`D`와 $`τ(A)`를 그 순서로 넘긴다. 그래서 이 후보의 오류는 $`(3×1,3×2)`다. `evalRight`는 오른쪽 $`y`를 먼저 평가한 뒤에도 `addMatrices a b`로 $`τ(A)`를 왼쪽에 두므로 $`(3×2,3×1)`을 낸다.

[C02-SWAP](chapter-02/index.html#C02-SWAP)의 $`E`를 $`ρ_D`에서 다시 보자. `evalRight`는 안쪽 덧셈의 리터럴 $`⟨B⟩`을 먼저 읽고 $`x`를 나중에 읽는다. 두 잎이 모두 성공하고 `addMatrices`에 $`D,B`를 그 순서로 넘기므로, `evalRight`의 오류 쌍은 $`(3×1,2×3)`이다. 왼쪽 우선의 `eval`도 같은 오류를 낸다. 평가 순서만 바꾼 효과는 위의 식처럼 두 자식이 서로 다른 오류를 낼 때 드러난다.

같은 $`E`를 `rightFirst`로 번역하면 $`B`를 먼저 스택에 쌓고 그 위에 $`D`를 쌓는다. `add`가 위에서 집은 $`D`를 오른쪽 값으로 쓰므로, `rightFirst`의 오류 쌍은 $`(2×3,3×1)`이다. 이어지는 전치 명령에 도달하기 전에 실행이 끝난다. 이 오류는 덧셈 하나만으로도 피연산자 순서가 바뀌었음을 보여 준다.

한 자식이 실패한 뒤 다른 쪽의 결과까지 관찰하려면 평가 도중의 상태를 드러내는 정의가 필요하다. 6장의 명령 하나 실행에서는 다음 명령으로 넘어가기 전의 상태를 스택으로 기록한다.

# 이 장에서 새로 소개한 Lean 구성 요소
%%%
tag := "constructs-errors"
%%%

:::table +header
*
  * 종류
  * 이름
  * 이 장에서 하는 일
*
  * 선언
  * `deriving`
  * 오류의 출력과 등식 판정을 만들도록 요청한다.
*
  * 계산
  * `Except`, `do`, `←`, `return`, `bind`
  * 성공한 값으로 뒷계산을 계속하고 오류에서는 끝낸다.
*
  * 좌표
  * 증거를 이름 붙이는 `if`, `Fin.cast`
  * 같은 행과 열 수의 증거를 얻어 같은 번호의 좌표를 두 행렬에서 읽는다.
*
  * 전술
  * `rw … at …`, `simp only`, `intro`, `exact`
  * 등식으로 가정을 고치거나 지정한 등식으로 계산을 정리하고, 전제를 받거나 목표 타입의 증거를 준다.
*
  * 검산
  * `#guard`
  * 구체 식의 관찰 결과를 예상한 수치와 비교한다.
:::

연습 문제는 [연습](chapter-02/index.html#ch02-exercises) 절에, 과제는 [과제](chapter-02/index.html#ch02-homework) 절에 있다.

# 연습
%%%
tag := "ch02-exercises"
number := false
%%%

먼저 손으로 좌표나 유도 나무를 적은 뒤 빈칸을 채운다. 각 결과에서 오류가 처음 생긴 규칙과 이미 생긴 오류를 전달하는 규칙을 구별해 보자. 설치와 시작 파일을 복사해 검사하는 방법은 [1장 연습](chapter-01/index.html#ch01-exercises) 머리의 실습 안내를 따른다.

## C02-PROBE · 행과 열을 모두 검사해야 하는 이유
%%%
tag := "C02-PROBE"
%%%

왼쪽의 값은 항상 2×3인 `A`다. 오른쪽에 넣을 두 행렬을 만든다. `rowOnly`는 열 수만 같고 `colOnly`는 행 수만 같다. 원소의 값은 자유롭게 고른다. 두 값이 어디까지 같은 좌표로 읽히고 어디부터 짝이 없는지도 종이에 적는다.

Lean에서는 두 행렬을 정의하고, 각 덧셈의 관찰이 주어진 모양 오류가 된다는 `row_mismatch`와 `col_mismatch`를 증명한다.

```
cp -n exercises/02/C02-PROBE.lean MyC02Probe.lean
python3 check_exercise.py C02-PROBE MyC02Probe.lean
```

[풀이](chapter-02/index.html#sol-C02-PROBE)

:::disclosure
힌트 · 오류가 모양을 알려 준다

`.shapeMismatch`의 둘째 쌍은 오른쪽 값의 모양이다. 그 모양의 행렬을 만들면 원소는 무엇이든 된다. 두 정리는 계산으로 확인되는 등식이다.
:::

## C02-SWAP · 오른쪽 우선과 피연산자 교환
%%%
tag := "C02-SWAP"
%%%

오른쪽 우선 평가 `evalRight`에서 $`E`와 $`⟨B⟩+x`의 결과를 두 환경에서 모두 구한다. 두 번째 식은 `sumExpr`의 피연산자를 맞바꾼 `swapExpr`다. 왼쪽 우선의 `eval`은 $`ρ_D`에서 아래 오류를 낸다.

```lean
def swapExpr : Expr := .add (.lit B) (.var "x")
#guard observe ρD swapExpr == .error (.shapeMismatch (2, 3) (3, 1))
```

이 두 식에서 먼저 평가할 자식만 바뀔 때 모양 오류의 순서쌍도 바뀌는지 적는다. 왼쪽 우선과 다른 답을 얻는 식의 조건을 `competing`과 대조해 한 문장으로 설명한다.

Lean에서는 네 등식과 성공 값 `swapAnswer`를 채운다.

```
cp -n exercises/02/C02-SWAP.lean MyC02Swap.lean
python3 check_exercise.py C02-SWAP MyC02Swap.lean
```

[풀이](chapter-02/index.html#sol-C02-SWAP)

:::disclosure
힌트 · `rfl`로 닫으려면

네 등식은 모두 계산으로 확인된다. `swapAnswer`를 원소 목록으로 적은 새 행렬은 `rfl`로 비교되지 않을 수 있다. `evalRight`가 마지막에 부르는 `addMatrices`가 무엇을 만드는지, `S`를 어떻게 정의했는지 떠올려 보자.
:::

# 과제
%%%
tag := "ch02-homework"
number := false
%%%

[1장 과제](chapter-01/index.html#ch01-homework)에서 정한 `scaleMatrix a m`은 모양을 그대로 두고 각 원소에 정수 `a`를 곱한다. 이번에는 덧셈과 스칼라곱을 함께 쓸 수 있는 언어를 평가한다. 과제는 모두 아래의 공용 정의를 쓴다. 새로 더한 것은 `SExpr`의 마지막 생성자 `scale`과 `seval`의 마지막 계산식이다.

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

## C02-SCALE · 전치와 스칼라곱
%%%
tag := "C02-SCALE"
%%%

1장 과제에서 증명한 `transpose_scale`은 행렬 두 개를 비교한다. 이 법칙을 식에 적용한다. 자식이 실패할 때에도 두 식이 같은 결과를 내는 이유를 쓴다.

Lean에서는 `seval_trans_scale`을 증명한다.

```
cp -n exercises/02/C02-SCALE.lean MyC02Scale.lean
python3 check_exercise.py C02-SCALE MyC02Scale.lean
```

[풀이](chapter-02/index.html#sol-C02-SCALE)

:::disclosure
힌트 · 자식의 결과로 나눈다

`simp only [seval]`로 양쪽의 계산식을 펼친 뒤 `seval ρ e`의 결과로 경우를 나눈다. 오류 갈래는 양쪽이 같은 오류에서 끝난다. 성공 갈래에는 어떤 행렬 등식이 남는가?
:::

# 풀이
%%%
tag := "ch02-solutions"
number := false
%%%

## C02-PROBE
%%%
tag := "sol-C02-PROBE"
%%%

`rowOnly`처럼 행을 하나 늘리면 마지막 행의 좌표에서 짝이 없다. `colOnly`처럼 열을 두 개 줄이면 둘째 열부터 짝이 없다. 행만 검사하는 덧셈은 `colOnly`를, 열만 검사하는 덧셈은 `rowOnly`를 걸러내지 못한다. 원소는 무엇이어도 된다.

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

## C02-SWAP
%%%
tag := "sol-C02-SWAP"
%%%

이 두 식에서는 어느 쪽을 먼저 읽어도 잎이 성공한다. 같은 두 값의 모양을 원래 피연산자 순서로 비교하므로 오류 쌍은 바뀌지 않는다. 성공 환경에서 교환한 합의 원소는 정수 덧셈의 순서만 달라 `S`와 같다. 두 자식이 모두 실패하고 그 오류가 다를 때에는 `competing`처럼 평가 순서가 결과에 나타난다. `swapAnswer`를 `S`처럼 `sumMatrix`로 정의하거나, `addMatrices`가 만드는 순서대로 `B`의 원소를 먼저 더하는 원소 함수로 적으면 `rfl`이 두 변을 같은 행렬로 계산한다. `A`의 원소를 먼저 적으면 두 원소 함수는 `Int.add_comm`으로만 같으므로 `rfl`은 실패하고, `funext`와 `Int.add_comm`으로 증명해야 한다.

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

자식이 오류이면 어느 바깥 연산도 행렬을 받지 않으므로 두 식은 같은 오류를 낸다. 성공일 때 두 번의 성공 갈래를 펼치면 1장의 좌표 법칙 `transpose_scale`이 남는다.

```lean -keep
theorem seval_trans_scale (ρ : Env) (a : Int) (e : SExpr) :
    seval ρ (.trans (.scale a e)) = seval ρ (.scale a (.trans e)) := by
  simp only [seval]
  cases seval ρ e with
  | ok m => simp only [bind, Except.bind, pure, Except.pure, transpose_scale]
  | error d => rfl
```

```lean -show
end Chapter02
```
