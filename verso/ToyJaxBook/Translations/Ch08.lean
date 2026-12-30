-- English SHA-256: f49d1d1179804d853ad5a36b8a07d5e8cd6d1e3bf9967894c37b3532314e5f9e
-- Terminology SHA-256: df52bcccefc75f80bb934e7573866474c5f1ace05fce9619a17e227b587db3f0
import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Translations.Ch07

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "모양 검사와 안전성" =>
%%%
tag := "ch08"
file := "chapter-08"
%%%

:::chapterGuide
*이 장에서.* 입력의 모양에서 식의 모양을 계산하는 검사를 한 번은 함수로, 한 번은 규칙 네 개로 정의한다. 이 검사를 통과한 식은 오류 없이 그 모양의 행렬로 평가됨을 증명하고, 최적화와 코드 생성이 이 보장을 지킴을 증명한다.

*선수 지식.* 2장, 3장, 5장, 7장.

*이어지는 내용.* [9장](chapter-09/index.html)에서는 기계가 명령을 하나씩 수행하는 과정을 따라가며 최종 상태를 실행 함수의 결과와 연결한다.
:::

*Lean 4* · [이 장의 Lean 파일](lean/Ch08.html) · [전체 Lean 소스](lean/index.html) · 모듈 `Chapter08` · 실습·과제 6문항 (`C08-INFER`–`C08-SCALE`)

:::keyTerms
용어 :: 기호 / Lean :: 뜻 :: 첫 등장
모양 환경 :: $`Γ`, `ShapeEnv` :: 각 입력 이름에 기대 모양 `(rows, cols)`를 대응시키는 함수 `String → Shape` :: §8.1
모양 추론 :: `shapeOf Γ e` :: 행렬 원소를 읽지 않고 식의 모양 `some s` 또는 `none`을 계산하는 함수 :: §8.1
모양 판단 :: $`Γ ⊢ e : s`, `HasShape` :: 모양 환경 $`Γ`에서 정적 모양 $`s`를 유도하는 4규칙 귀납 술어 :: §8.2
맞는 환경 :: `Fits Γ ρ` :: 정적 모양과 실행 행렬을 잇는 연결 조건 `∀ x, shape (ρ x) = Γ x` :: §8.2
안전성 :: `safety`, `compiled_safe` :: 모양 검사를 통과한 식은 평가와 코드 실행 모두 오류 없이 끝난다는 정리 :: §8.4, §8.6
:::

JAX는 함수를 컴파일하기 전에, 각 배열의 모양과 원소 타입만 기록한 추상 값으로 그 함수를 추적한다. 추적은 모든 중간 배열의 모양을 계산하고, 모양이 맞지 않는 배열끼리의 연산은 숫자를 하나도 읽기 전에 추적 단계에서 실패한다. 2장의 평가기는 같은 실패를 입력 행렬을 읽은 뒤 실행 도중에야 찾는다.

*입력의 모양만 보고 식이 오류 없이 평가된다고 말할 수 있는가?*

2장의 평가기가 이상화된 인터프리터라면, 이 장의 검사는 이상화된 타입 검사기다. 평가기가 행렬로 계산하는 자리에서 검사는 모양으로 계산한다. 검사를 함수로(정의 8.1), 그리고 규칙 네 개로(정의 8.2) 정의하고, 두 정의가 일치함을 증명한다(정리 8.4). 주된 결과는 *안전성*이다(정리 8.6). 행렬이 기대한 모양을 가진 환경에서는, 검사를 통과한 식이 오류 없이 추론한 모양의 행렬로 평가된다. 그 역도 성립한다(정리 8.7). 최적화기가 모양을 지키므로(정리 8.9), 검사를 통과한 식의 생성 코드는 오류 없이 실행된다(따름정리 8.10).

:::figureDiagram "ch08-static-shape-safety"
컴파일 시점의 모양 검사(`shapeOf` / `HasShape`)와 `Fits Γ ρ` 조건이 `opt`와 `compile`을 거쳐 실행 시점의 `EvalError`와 `VMError` 오류를 배제하는 구조.
:::

:::table +header
*
  * 비교 기준
  * 동적 실행 검사 (`eval`, 2장)
  * 정적 모양 검사 (`shapeOf` / `HasShape`, 8장)
*
  * 필요한 입력 정보
  * 모든 행렬 원소를 다 담은 실행 환경 `Env`
  * 이름에 `(rows, cols)` 쌍만 부여하는 모양 환경 `ShapeEnv`
*
  * 불일치를 잡아내는 시점
  * 앞선 행렬 연산들을 실행한 뒤 실행 도중에 발견
  * 행렬 원소를 하나도 읽기 전인 컴파일 시점에 즉시 발견
*
  * 실패 표현
  * 왼쪽 모양부터 기록한 첫 오류 `Except.error (.shapeMismatch p q)`
  * `Option.none` (`HasShape` 유도의 부재이므로 평가 순서와 무관!)
*
  * 하류 단계 보장
  * 구체 환경 `ρ` *하나*에서 일어난 결과만 알려 줌
  * `compiled_safe`: `Fits Γ ρ`를 만족하는 *모든* `ρ`에서 `ok (m :: st)` 보장
:::

이 장이 쓰는 앞 장의 결과는 다음과 같다.

:::table +header
*
  * 번호
  * 진술
  * Lean 이름
*
  * 정의 1.1
  * 모양이 $`r×c`인 행렬 $`m`의 전치 $`τ(m)`은 모양이 $`c×r`이다.
  * `shape`, `transpose`
*
  * 정의 2.1, 2.2, 2.4, 보조정리 2.3
  * 덧셈은 두 모양이 같을 때에만 성공하고, 그렇지 않으면 왼쪽 모양을 먼저 적은 $`\mathrm{mismatch}(p,q)`로 실패한다. `eval ρ e`는 $`\mathrm{ok}(m)`이거나 첫 오류이고, 덧셈은 왼쪽 피연산자를 먼저 평가한다.
  * `addMatrices`, `addMatrices_ok`, `addMatrices_mismatch`, `eval`
*
  * §2.6.2
  * 식 `competing`에서 바깥 덧셈의 두 자식은 서로 다른 오류로 실패한다.
  * `competing`
*
  * 정의 3.1, 정리 3.2와 3.3, 따름정리 3.4, 보조정리 3.5
  * 평가 규칙과 `eval`은 일치하며, 한 방향은 규칙 귀납으로, 다른 방향은 구조적 귀납으로 증명한다. 그래서 결과는 하나뿐이다. 역전은 규칙의 결론에서 전제를 거꾸로 읽어 낸다.
  * `Evaluates`, `evaluates_iff`, `evaluates_deterministic`, `trans_error_inv`
*
  * 정의 5.1과 정리 5.3
  * $`\mathrm{opt}`는 식을 잎부터 다시 짓고, 전치마다 `cancelPair`가 자식이 이미 가진 전치를 지운다. 모든 값과 첫 오류를 지킨다.
  * `opt`, `cancelPair`, `opt_equiv`
*
  * 정리 7.2와 따름정리 7.3
  * 어떤 시작 스택 $`s`에서든 생성 코드 $`G(e)`는, $`e`가 $`\mathrm{ok}(m)`을 내면 $`\mathrm{ok}(m::s)`를, $`e`가 $`\mathrm{error}(d)`를 내면 $`\mathrm{error}(\mathrm{eval}(d))`를 낸다. 스택 부족은 일어나지 않는다.
  * `compile_stack`, `compile_no_underflow`
:::

```lean -show
namespace Chapter08

open Chapter01 (Matrix shape transpose scaleMatrix)
open Chapter02 (Expr Env EvalError eval evalRight sumMatrix addMatrices addMatrices_ok
  addMatrices_mismatch eval_trans eval_add competing SExpr seval seval_scale)
open Chapter04 (A B D ρA ρD sumExpr bigE)
open Chapter05 (opt cancelPair)
open Chapter06 (Stack run)
open Chapter07 (compile compile_stack nested)
```

# 실행 전에 모양을 안다는 것
%%%
tag := "shapes-before-running"
%%%

1장에서 보았듯이 이름은 환경이 그 행렬을 정하기 전까지 자기 모양이 없다. 입력이 생기기 전에 돌아가는 검사는 모양을 다른 곳에서 얻어야 한다. *모양 환경* $`Γ`는 모든 이름에 모양을 준다. 이 장은 모양 환경 두 개를 쓴다. $`Γ_A`는 $`x`에 2×3을, 다른 모든 이름에 3×1을 준다. 이것이 $`ρ_A`의 모양이다. $`Γ_D`는 모든 이름에 3×1을 준다. 이것이 $`ρ_D`의 모양이다.

예는 앞 장들의 행렬을 쓴다. $`A`와 $`B`는 2×3, $`D`는 3×1이고, $`ρ_A`는 $`x`에 $`A`를, $`ρ_D`는 $`x`에 $`D`를 주며, 두 환경 모두 다른 이름에는 $`D`를 준다.

$`Γ_A`에서 $`E=T(T(x+⟨B⟩))`의 모양은 잎부터 구한다. 이름 $`x`의 모양은 $`Γ_A(x)=2×3`이고, 리터럴 $`⟨B⟩`의 모양은 $`B`의 모양인 2×3이다. 덧셈의 두 모양이 같으므로, 정의 2.1의 합처럼 $`x+⟨B⟩`의 모양은 2×3이다. 전치는 두 수를 맞바꾸므로 $`T(x+⟨B⟩)`의 모양은 3×2이고, $`E`는 다시 2×3이다.

$`Γ_D`에서 이름 $`x`의 모양은 3×1이고, $`⟨B⟩`는 여전히 2×3이다. 덧셈의 두 모양이 다르므로 덧셈에는 모양이 없고, 그 위의 두 전치에도 모양이 없다. 표는 $`E`의 모든 부분식을 보인다.

:::table +header
*
  * 부분식
  * $`Γ_A`에서의 모양
  * $`Γ_D`에서의 모양
*
  * $`x`
  * 2×3
  * 3×1
*
  * $`⟨B⟩`
  * 2×3
  * 2×3
*
  * $`x+⟨B⟩`
  * 2×3
  * 없음, 3×1 ≠ 2×3이므로
*
  * $`T(x+⟨B⟩)`
  * 3×2
  * 없음
*
  * $`E`
  * 2×3
  * 없음
:::

이 계산의 어느 단계도 행렬의 성분을 읽지 않았지만, 두 열 모두 2장의 실행과 일치한다. $`ρ_A`에서 $`E`는 2×3 행렬 $`S=A+B`로 평가된다. $`ρ_D`에서는 같은 덧셈에서 $`\mathrm{mismatch}(3×1,\,2×3)`으로 실패한다. $`Γ_D`의 열은 검사가 실패했다는 사실만 적고, 어느 모양끼리 부딪쳤는지는 적지 않는다. 이 차이는 §8.7.1에서 다시 다룬다.

*정의 8.1 (모양 추론).* 모양은 자연수의 쌍 $`(r,c)`이고, $`\mathrm{swap}(r,c)=(c,r)`이다. 모양 환경 $`Γ`는 모든 이름에 모양을 준다. *모양 추론* $`\mathrm{shapeOf}\ Γ\ e`는 모양 $`s`에 대한 $`\mathrm{some}(s)`이거나 $`\mathrm{none}`이며, $`e`에 대한 재귀로 정의한다.

$$`\mathrm{shapeOf}\ Γ\ ⟨m⟩=\mathrm{some}(\mathrm{shape}(m)),\qquad \mathrm{shapeOf}\ Γ\ x=\mathrm{some}(Γ(x))`

전치에서는, $`\mathrm{shapeOf}\ Γ\ e=\mathrm{some}(s)`이면 $`\mathrm{shapeOf}\ Γ\ (T(e))=\mathrm{some}(\mathrm{swap}(s))`이고, $`\mathrm{shapeOf}\ Γ\ e=\mathrm{none}`이면 결과도 그렇다.

덧셈에서는, $`\mathrm{shapeOf}\ Γ\ l=\mathrm{some}(p)`이고 $`\mathrm{shapeOf}\ Γ\ r=\mathrm{some}(q)`이며 $`p=q`이면 결과는 $`\mathrm{some}(p)`이다. 나머지 모든 경우에는 $`\mathrm{none}`이다.

이 정의는 정의 2.4를 절마다 그대로 따르되, 행렬 자리에 모양을, $`τ` 자리에 $`\mathrm{swap}`을, 오류 자리에 $`\mathrm{none}`을 놓는다. `eval`은 계산한 두 행렬의 모양을 비교하고, $`\mathrm{shapeOf}`는 추론한 두 모양을 비교한다. 한 가지 차이는 뒤에서 중요해진다. $`\mathrm{none}`은 아무 정보도 담지 않으므로, 검사가 덧셈의 어느 자식을 먼저 보든 상관없다.

Lean에서 없을 수도 있는 결과는 `Option Shape` 타입을 가지며, 그 값은 `some s`와 `none`이다. `Shape`는 0장에서도 `Shape`라고 부른 쌍 타입 `Nat × Nat`의 약칭이고, 라이브러리 함수 `Prod.swap`은 쌍의 두 성분을 맞바꾼다.

```lean (name := shapeOf)
abbrev Shape := Nat × Nat

abbrev ShapeEnv := String → Shape

def shapeOf (Γ : ShapeEnv) : Expr → Option Shape
  | .lit m => some (shape m)
  | .var x => some (Γ x)
  | .trans e => (shapeOf Γ e).map Prod.swap
  | .add l r =>
    match shapeOf Γ l, shapeOf Γ r with
    | some p, some q => if p = q then some p else none
    | _, _ => none
```

`Option.map f`는 `some` 안에 `f`를 적용하고 `none`은 그대로 두므로, 전치의 절이 한 줄에 들어간다. 덧셈의 절은 두 값을 한꺼번에 매칭한다. 패턴 `some p, some q`는 두 자식 모두 모양이 있기를 요구하고, 패턴 `_, _`는 나머지 세 조합을 받는다. 그 세 조합에서는 어느 한 자식이 `none`을 낸다. 조건 `p = q`는 두 수 쌍을 비교하며, Lean은 이를 계산으로 판정한다.

두 모양 환경은 행렬의 환경과 같은 방식으로 만든다. `shapes p q`는 `x`에 `p`를, 다른 모든 이름에 `q`를 준다. 이어서 `rfl`은 표의 칸 세 개를 계산으로 확인하고, `#eval`은 결과 세 개를 더 출력한다.

```lean (name := shapeEnvs)
def shapes (p q : Shape) : ShapeEnv :=
  fun name => if name == "x" then p else q

def ΓA : ShapeEnv := shapes (2, 3) (3, 1)

def ΓD : ShapeEnv := shapes (3, 1) (3, 1)

example : shapeOf ΓA sumExpr = some (2, 3) := rfl

example : shapeOf ΓA bigE = some (2, 3) := rfl

example : shapeOf ΓD bigE = none := rfl
```

```lean (name := shapeEval)
#eval [shapeOf ΓA (.trans sumExpr), shapeOf ΓD (.trans (.var "x")), shapeOf ΓD sumExpr]
```

```leanOutput shapeEval
[some (3, 2), some (1, 3), none]
```

첫 결과와 마지막 결과는 표의 칸이다. 가운데 결과는 표에 없다. $`Γ_D`에서 식 $`T(x)`의 모양은 1×3이다. $`E`의 실패는 $`x`가 아니라 덧셈에 있기 때문이다.

# 모양 규칙 네 개
%%%
tag := "shape-rules"
%%%

3장은 평가를 함수와 규칙 두 가지로 기술했고, 모양에도 같은 일을 한다. *모양 판단* $`Γ⊢e:s`는 "$`Γ`에서 식 $`e`의 모양은 $`s`다"라고 읽는다.

*정의 8.2 (모양 판단).* $`Γ⊢e:s`는 다음 규칙 네 개를 유한 번 써서 유도할 수 있을 때 성립한다.

$$`\dfrac{}{Γ⊢⟨m⟩:\mathrm{shape}(m)}\;\textsf{Lit}\qquad \dfrac{}{Γ⊢x:Γ(x)}\;\textsf{Var}\qquad \dfrac{Γ⊢e:s}{Γ⊢T(e):\mathrm{swap}(s)}\;\textsf{T}\qquad \dfrac{Γ⊢l:s\quad Γ⊢r:s}{Γ⊢l+r:s}\;\textsf{Add}`

규칙 Add는 두 단계로 읽는다. (1) $`l`의 모양이 $`s`이고 (2) $`r`의 모양도 같은 $`s`이면, $`l+r`의 모양은 $`s`다. 두 전제에 같은 글자 $`s`를 쓴 것이 바로 정의 2.1의 모양 검사다. 정의 3.1의 규칙 여덟 개에는 오류를 내는 규칙이 있었지만, 여기에는 모양이 서로 다른 두 행렬의 덧셈에 적용되는 규칙이 없다. 검사의 실패는 따로 있는 판단이 아니라 유도가 없다는 사실이다.

$`Γ_A`에서 $`E`의 유도는 §8.1의 계산을 되풀이한다. Var와 Lit가 두 잎에 모양 2×3을 주고, 두 모양이 같으므로 Add가 적용되며, T는 매번 맞바꾼다.

$$`\dfrac{\dfrac{\dfrac{\dfrac{}{Γ_A⊢x:2×3}\;\textsf{Var}\quad \dfrac{}{Γ_A⊢⟨B⟩:2×3}\;\textsf{Lit}}{Γ_A⊢x+⟨B⟩:2×3}\;\textsf{Add}}{Γ_A⊢T(x+⟨B⟩):3×2}\;\textsf{T}}{Γ_A⊢E:2×3}\;\textsf{T}`

$`Γ_D`에서는 어떤 $`s`에 대해서도 $`Γ_D⊢x+⟨B⟩:s`로 끝나는 유도가 없다. 그런 유도는 Add로만 끝날 수 있고, 그 전제는 $`Γ_D⊢x:s`와 $`Γ_D⊢⟨B⟩:s`다. 첫 전제는 Var만 유도하므로 $`s`는 3×1이어야 한다. 둘째 전제는 Lit만 유도하므로 $`s`는 2×3이어야 한다. 이것이 보조정리 3.5와 같은 역전이다. 판단의 꼴을 보면 그 유도를 끝낼 수 있는 규칙을 안다.

Lean에서 이 판단은 규칙마다 생성자가 하나씩 있는 귀납 술어다. 모양 환경은 매개변수이고, 식과 모양은 인덱스다.

```lean (name := HasShape)
inductive HasShape (Γ : ShapeEnv) : Expr → Shape → Prop where
  | lit (m : Matrix) : HasShape Γ (.lit m) (shape m)
  | var (x : String) : HasShape Γ (.var x) (Γ x)
  | trans {e : Expr} {s : Shape} : HasShape Γ e s → HasShape Γ (.trans e) s.swap
  | add {l r : Expr} {s : Shape} :
      HasShape Γ l s → HasShape Γ r s → HasShape Γ (.add l r) s
```

`s.swap`은 `Prod.swap s`다. `Shape`는 `abbrev`이므로 Lean은 그 너머의 `Nat × Nat`을 보고 라이브러리 함수를 찾는다. 함수 `Shape.swap`을 따로 정의하면 같은 표기가 대신 그 함수를 고른다. 그러면 증명은 한 연산을 가리키는 두 함수를 만난다. 규칙은 한쪽을 쓰고, `Prod.swap_swap` 같은 라이브러리 보조정리는 다른 쪽을 쓴다.

$`E`의 유도는 나무의 뿌리부터 잎 쪽으로 쓴, 생성자로 만든 항이 된다. 모양은 Lean이 채운다. `.add`를 받아들이려면 Lean은 `ΓA "x"`와 `shape B`가 같은 쌍임도 계산해야 한다.

```lean (name := bigE_shape)
theorem bigE_shape : HasShape ΓA bigE (2, 3) :=
  .trans (.trans (.add (.var "x") (.lit B)))
```

$`Γ_D`에서의 역전은 `cases`가 수행한다. 덧셈에 관한 판단을 결론으로 내는 생성자는 `add`뿐이므로, `cases h`는 전제 `hl`과 `hr`을 가진 경우 하나를 남긴다. `cases hl`은 이름에 관한 판단을 결론으로 내는 생성자가 `var`뿐임을 확인하고 모양을 `ΓD "x"`로 정한다. `cases hr`은 같은 모양을 `shape B`로도 정해야 한다. Lean은 두 쌍 3×1과 2×3을 계산하고, 적용되는 생성자가 없으므로 이 경우를 닫는다.

```lean (name := sum_no_shape)
example (s : Shape) : ¬ HasShape ΓD sumExpr s := by
  intro h
  cases h with
  | add hl hr =>
    cases hl
    cases hr
```

판단은 모양을 말하지만 실행은 행렬을 쓴다. $`Γ_A⊢E:2×3`은 $`x`가 3×1인 $`ρ_D`에 대해 아무것도 약속할 수 없다. $`Γ`에서의 판단은 행렬의 모양이 $`Γ`가 준 모양과 같은 환경에 대해서만 말할 수 있다.

*정의 8.3 (맞는 환경).* 모든 이름 $`x`에 대해 $`\mathrm{shape}(ρ(x))=Γ(x)`이면 환경 $`ρ`가 모양 환경 $`Γ`에 *맞는다*고 한다.

$`ρ_A`는 $`Γ_A`에 맞고, $`ρ_D`는 $`Γ_D`에 맞는다. $`ρ_D(x)=D`는 3×1이므로 $`ρ_D`는 $`Γ_A`에 맞지 않는다. Lean에서 `Fits`는 모든 이름에 관한 명제다. $`ρ_A`에 대한 증명은 5장 §5.2에서 처음 도입하고 7장 §7.3에서도 쓴 `change`로 양변을 각자의 `if` 식으로 펼친다. 이어서 `cases x == "x"`가 불 검사로 경우를 나누고, 각 경우에서 양변은 같은 쌍으로 계산된다.

```lean (name := Fits)
def Fits (Γ : ShapeEnv) (ρ : Env) : Prop := ∀ x, shape (ρ x) = Γ x

theorem fitsA : Fits ΓA ρA := by
  intro x
  change shape (if x == "x" then A else D) = (if x == "x" then (2, 3) else (3, 1))
  cases x == "x" <;> rfl
```

# 규칙과 추론의 일치
%%%
tag := "rules-and-inference"
%%%

이제 검사를 기술하는 방법이 두 가지다. 3장에서 평가를 기술하는 방법이 두 가지였던 것과 같다. 둘이 일치한다는 증명도 정리 3.2와 3.3의 구조를 따른다.

*정리 8.4 (규칙과 추론의 일치).* 모든 모양 환경 $`Γ`, 식 $`e`, 모양 $`s`에 대해, $`Γ⊢e:s`가 성립할 필요충분조건은 $`\mathrm{shapeOf}\ Γ\ e=\mathrm{some}(s)`이다.

_증명._ (⇒) 정리 3.2처럼 유도에 대한 규칙 귀납으로 증명한다. Lit와 Var에서 함수는 $`\mathrm{some}(\mathrm{shape}(m))`과 $`\mathrm{some}(Γ(x))`를 낸다. T에서는 귀납가정이 자식에 대해 $`\mathrm{some}(s)`를 주고, 전치의 절이 $`\mathrm{some}(\mathrm{swap}(s))`를 낸다. Add에서는 귀납가정이 두 자식 모두에 대해 $`\mathrm{some}(s)`를 주고, 검사 $`s=s`가 성공하므로 결과는 $`\mathrm{some}(s)`다.

(⇐) 정리 3.3처럼 $`e`에 대한 구조적 귀납으로, 모든 $`s`에 대해 증명한다. 잎은 자기 모양의 $`\mathrm{some}`을 내므로 $`s`는 그 모양이고, Lit나 Var가 적용된다. $`T(c)`에서는 함수가 $`c`에 대해 $`\mathrm{none}`을 낼 수 없다. 그러면 $`T(c)`도 $`\mathrm{none}`을 내기 때문이다. 따라서 $`c`는 $`s=\mathrm{swap}(p)`인 $`\mathrm{some}(p)`를 내고, 귀납가정과 규칙 T가 유도를 준다. $`l+r`에서는 두 자식이 $`p=q`인 $`\mathrm{some}(p)`와 $`\mathrm{some}(q)`를 내야 하고, 그러면 $`s=p`다. 나머지 모든 경우에 함수는 $`\mathrm{none}`을 낸다. 귀납가정과 규칙 Add가 유도를 준다. □

둘째 방향에는 모든 모양에 대한 귀납가정이 필요하다. $`T(c)`의 자식은 모양이 $`s`가 아니라 $`p`이기 때문이다. Lean에서는 이것이 `generalizing s`다. 6장 §6.5에서 처음 도입했고 7장의 `compile_stack`에서 시작 스택을 일반화할 때 쓴 방식이다.

```lean (name := hasShape_iff)
theorem hasShape_iff {Γ : ShapeEnv} {e : Expr} {s : Shape} :
    HasShape Γ e s ↔ shapeOf Γ e = some s := by
  constructor
  · intro h
    induction h with
    | lit m => rfl
    | var x => rfl
    | trans _ ih => simp only [shapeOf, ih, Option.map_some]
    | add _ _ ihl ihr => simp only [shapeOf, ihl, ihr, ↓reduceIte]
  · intro h
    induction e generalizing s with
    | lit m =>
      cases h
      exact .lit m
    | var x =>
      cases h
      exact .var x
    | trans c ih =>
      cases hc : shapeOf Γ c with
      | none => simp only [shapeOf, hc, Option.map_none] at h; cases h
      | some p =>
        simp only [shapeOf, hc, Option.map_some, Option.some.injEq] at h
        subst h
        exact .trans (ih hc)
    | add l r ihl ihr =>
      cases hl : shapeOf Γ l with
      | none => simp only [shapeOf, hl] at h; cases h
      | some p =>
        cases hr : shapeOf Γ r with
        | none => simp only [shapeOf, hl, hr] at h; cases h
        | some q =>
          by_cases hpq : p = q
          · simp only [shapeOf, hl, hr, hpq, ↓reduceIte, Option.some.injEq] at h
            subst hpq h
            exact .add (ihl hl) (ihr hr)
          · simp only [shapeOf, hl, hr, hpq, ↓reduceIte] at h
            cases h
```

`constructor`는 0장에서처럼 `↔`를 두 함의로 나눈다. 첫 함의에서는 `simp only`가 귀납가정으로 함수를 고쳐 쓴다. `↓reduceIte`는 7장이 쓴 `↓reduceDIte`의 `if` 판으로, `simp`가 조건(여기서는 `s = s`)을 줄이면 `if`의 한 갈래를 고른다. 둘째 함의에서는 자식의 결과마다 `cases … with`의 갈래가 하나씩 생긴다. `h`가 `none`과 `some s`를 같다고 하는 갈래에서는 두 값을 같게 만드는 생성자가 없으므로 `cases h`가 목표를 닫는다. 두 자식 모두 모양이 있는 갈래에서는 `subst`가 `q`와 `s`를 `p`로 바꾼다.

*따름정리 8.5 (모양의 유일성).* $`Γ⊢e:s_1`이고 $`Γ⊢e:s_2`이면 $`s_1=s_2`이다.

_증명._ 정리 8.4에 따라 $`\mathrm{some}(s_1)=\mathrm{shapeOf}\ Γ\ e=\mathrm{some}(s_2)`이고, $`\mathrm{some}`은 단사다. □

이는 결과에 대한 따름정리 3.4의 논증과 같다. 함수와 일치하는 판단은 그 함수의 유일성을 물려받는다. Lean에서는 `rw [hasShape_iff] at h₁ h₂`가 두 판단을 등식으로 바꾸고, `Option.some.inj`가 `some`을 벗긴다.

```lean (name := hasShape_unique)
theorem hasShape_unique {Γ : ShapeEnv} {e : Expr} {s₁ s₂ : Shape}
    (h₁ : HasShape Γ e s₁) (h₂ : HasShape Γ e s₂) : s₁ = s₂ := by
  rw [hasShape_iff] at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂
```

# 안전성: 검사를 통과한 식은 실패하지 않는다
%%%
tag := "safety"
%%%

이제 판단이 평가를 만난다. $`Γ_A⊢E:2×3`이 $`ρ_A`에 의미가 있으려면, $`ρ_A`에서 $`E`를 평가하면 2×3 행렬로 성공해야 한다. 안전성은 이를 모든 식과 모든 맞는 환경에 대해 말한다.

:::annotatedFormula
$`\mathrm{Fits}\ \Gamma\ \rho \;\land\; (\Gamma \vdash e : s) \;\Longrightarrow\; \exists m,\; \mathrm{eval}\ \rho\ e = \mathrm{ok}(m) \;\land\; \mathrm{shape}(m) = s`

*환경 적합 조건 (`Fits Γ ρ`)*: 오직 변수 잎(`.var x`)에서만 쓰여 실제 행렬 모양 `shape (ρ x)`를 정적 모양 `Γ x`와 일치시킨다.

*강화된 존재 증인 (`eval ρ e = .ok m ∧ shape m = s`)*: 결론 안에 `.ok m`과 함께 `shape m = s`를 묶어 두어야 `.add` 갈래에서 `addMatrices_ok`에 넘길 `a.rows = b.rows`와 `a.cols = b.cols`가 나온다!
:::

*증명 전략.* 모양 판단 유도 `h : HasShape Γ e s`에 대한 *규칙 귀납*(`induction h with`)으로 `safety`를 증명한다. `HasShape`에는 오류 규칙이 없으므로 네 개의 성공 생성자(`lit`, `var`, `trans`, `add`)만 나타난다. 존재 귀납가정 `ihl`과 `ihr` 안에 `shape m = s`를 함께 실어 두면 `add` 갈래에서 `hsa : shape a = s`와 `hsb : shape b = s`를 이어 `shape a = shape b`를 얻고, `congrArg Prod.fst`와 `congrArg Prod.snd`로 두 축 등식을 꺼내 `addMatrices_ok`로 곧바로 닫을 수 있다.

*정리 8.6 (안전성).* $`ρ`가 $`Γ`에 맞고 $`Γ⊢e:s`이면, $`\mathrm{shape}(m)=s`인 어떤 행렬 $`m`에 대해 $`\mathrm{eval}\ ρ\ e=\mathrm{ok}(m)`이다.

검사는 성분을 하나도 보지 않으므로, 결론은 특정한 행렬을 지목하지 않는다. 그리고 결론은 성공보다 더 많은 것을 말한다. 그 행렬은 추론한 모양을 가진다. Add 경우에서 보듯이 증명에는 이 덧붙은 부분이 필요하다.

_증명._ $`Γ⊢e:s`에 대한 규칙 귀납으로 증명한다.

_Lit 경우._ $`\mathrm{eval}\ ρ\ ⟨m⟩=\mathrm{ok}(m)`이고, $`m`의 모양은 $`\mathrm{shape}(m)`이다.

_Var 경우._ $`\mathrm{eval}\ ρ\ x=\mathrm{ok}(ρ(x))`이고, $`ρ`가 $`Γ`에 맞으므로 $`\mathrm{shape}(ρ(x))=Γ(x)`이다. 환경이 맞는다는 가정은 여기에서만 쓴다.

_T 경우._ 귀납가정이 $`\mathrm{eval}\ ρ\ e=\mathrm{ok}(m)`이고 $`\mathrm{shape}(m)=s`인 $`m`을 준다. 그러면 $`\mathrm{eval}\ ρ\ (T(e))=\mathrm{ok}(τ(m))`이고, 정의 1.1에 따라 $`τ(m)`의 모양은 $`\mathrm{swap}(s)`이다.

_Add 경우._ 귀납가정이 $`\mathrm{eval}\ ρ\ l=\mathrm{ok}(a)`, $`\mathrm{eval}\ ρ\ r=\mathrm{ok}(b)`, $`\mathrm{shape}(a)=s=\mathrm{shape}(b)`인 $`a`와 $`b`를 준다. 모양이 같으면 행 수와 열 수가 같으므로, 보조정리 2.3에 따라 덧셈은 합의 $`\mathrm{ok}`를 낸다. 합의 모양은 $`a`의 모양, 곧 $`s`다. □

결론에 $`\mathrm{shape}(m)=s`가 없으면, Add 경우의 귀납가정은 $`l`과 $`r`이 성공한다는 것만 말한다. 그 값들을 더할 수 있다는 말은 어디에도 없으므로 이 경우를 끝낼 수 없다. 7장에서 시작 스택을 임의로 둔 것처럼, 더 강한 진술이 귀납을 통과시킨다.

```lean (name := safety)
theorem safety {Γ : ShapeEnv} {ρ : Env} {e : Expr} {s : Shape}
    (hfit : Fits Γ ρ) (h : HasShape Γ e s) :
    ∃ m, eval ρ e = .ok m ∧ shape m = s := by
  induction h with
  | lit m => exact ⟨m, rfl, rfl⟩
  | var x => exact ⟨ρ x, rfl, hfit x⟩
  | trans _ ih =>
    obtain ⟨m, hm, hs⟩ := ih
    refine ⟨transpose m, ?_, ?_⟩
    · rw [eval_trans, hm]
      rfl
    · rw [← hs]
      rfl
  | add _ _ ihl ihr =>
    obtain ⟨a, ha, hsa⟩ := ihl
    obtain ⟨b, hb, hsb⟩ := ihr
    have hab : shape a = shape b := hsa.trans hsb.symm
    have hr : a.rows = b.rows := congrArg Prod.fst hab
    have hc : a.cols = b.cols := congrArg Prod.snd hab
    refine ⟨sumMatrix a b hr hc, ?_, hsa⟩
    rw [eval_add, ha, hb]
    exact addMatrices_ok a b hr hc
```

결론은 연언을 품은 존재 명제다. `⟨m, rfl, rfl⟩`은 증인과 두 증명을 밝혀 이를 증명하고, `obtain`은 그런 꼴의 가정을 분해한다(0장). `refine ⟨w, ?_, ?_⟩`는 증인 `w`를 바로 주고 각 `?_`를 새 목표로 남긴다. 표는 `add` 경우를 따라간다. 패턴 `add _ _ ihl ihr`는 두 피연산자와 그 모양에 이름을 붙이지 않으므로, Lean은 이들을 `l✝`, `r✝`, `s✝`로 보인다. 표에서는 `l`, `r`, `s`로 적는다.

:::table +header
*
  * 전술
  * 적용 후 목표
*
  * (경우의 시작)
  * `⊢ ∃ m, eval ρ (l.add r) = .ok m ∧ shape m = s`이고, `l`과 `r`에 관한 존재 명제 `ihl`과 `ihr`가 있다.
*
  * `obtain ⟨a, ha, hsa⟩ := ihl`, `obtain ⟨b, hb, hsb⟩ := ihr`
  * 목표는 같고, `ha : eval ρ l = .ok a`, `hsa : shape a = s`, `hb : eval ρ r = .ok b`, `hsb : shape b = s`가 생긴다.
*
  * `have` 세 줄
  * 목표는 같고, `hab : shape a = shape b`가 생긴다. `congrArg Prod.fst hab`와 `congrArg Prod.snd hab`는 양변의 성분을 꺼내 `hr : a.rows = b.rows`와 `hc : a.cols = b.cols`를 준다.
*
  * `refine ⟨sumMatrix a b hr hc, ?_, hsa⟩`
  * `⊢ eval ρ (l.add r) = .ok (sumMatrix a b hr hc)`. 합의 모양은 정의상 `a`의 모양이므로 Lean은 둘째 성분으로 `hsa`를 받아들인다.
*
  * `rw [eval_add, ha, hb]`
  * `⊢ ((Except.ok a).bind fun a => (Except.ok b).bind fun b => addMatrices a b) = .ok (sumMatrix a b hr hc)`
*
  * `exact addMatrices_ok a b hr hc`
  * 목표가 없다. `.ok`의 두 `bind`가 계산되고, 남는 등식은 보조정리 2.3 (a)다.
:::

$`E`에 대해 `fitsA`와 `bigE_shape`는 아무것도 실행하지 않고 $`ρ_A`에서의 성공을 약속한다. 증인은 2장이 계산한 값 $`S`다.

```lean (name := safetyE)
example : ∃ m, eval ρA bigE = .ok m ∧ shape m = (2, 3) := safety fitsA bigE_shape
```

# 완전성, 그리고 검사 실패의 의미
%%%
tag := "completeness"
%%%

안전성은 통과한 검사에서 성공한 실행으로 간다. *완전성*은 성공한 실행에서 검사로 거꾸로 간다. $`Γ`에 맞는 환경에서 $`e`가 행렬로 평가되면, 검사는 그 행렬의 모양으로 통과한다.

*정리 8.7 (완전성).* $`ρ`가 $`Γ`에 맞고 $`\mathrm{eval}\ ρ\ e=\mathrm{ok}(m)`이면 $`Γ⊢e:\mathrm{shape}(m)`이다.

_증명._ $`e`에 대한 구조적 귀납으로, 모든 $`m`에 대해 증명한다. $`⟨n⟩`에서 값 $`m`은 $`n`이고 Lit가 적용된다. $`x`에서 값은 $`ρ(x)`이고, 환경이 맞으므로 $`\mathrm{shape}(ρ(x))`가 $`Γ(x)`가 되어 Var가 적용된다. $`T(c)`가 성공했다는 것은 $`c`가 어떤 $`n`으로 성공했고 $`m=τ(n)`이라는 뜻이다. 귀납가정이 $`Γ⊢c:\mathrm{shape}(n)`을 주고, 규칙 T가 $`τ(n)`의 모양인 $`\mathrm{swap}(\mathrm{shape}(n))`을 준다.

$`l+r`이 성공했다는 것은 $`l`이 $`a`를, $`r`이 $`b`를 냈고 $`\mathrm{add}(a,b)=\mathrm{ok}(m)`이라는 뜻이다. 보조정리 2.3 (b)에 따라 $`a`와 $`b`의 모양은 같다. 다르다면 덧셈이 실패했을 것이다. 따라서 $`m`은 합이고, 모양은 $`a`의 모양이자 $`b`의 모양이다. 귀납가정과 규칙 Add가 $`Γ⊢l+r:\mathrm{shape}(a)`를 준다. □

정리 8.6과 8.7을 합치면, 맞는 환경에서는 평가가 성공할 때 정확히 검사가 통과한다. 그러므로 검사의 실패는 실행의 실패를 예측한다.

*따름정리 8.8 (검사의 실패는 실행의 실패를 예측한다).* $`ρ`가 $`Γ`에 맞고 $`\mathrm{shapeOf}\ Γ\ e=\mathrm{none}`이면, 어떤 오류 $`d`에 대해 $`\mathrm{eval}\ ρ\ e=\mathrm{error}(d)`이다.

_증명._ $`\mathrm{eval}\ ρ\ e=\mathrm{ok}(m)`이라고 하자. 정리 8.7이 $`Γ⊢e:\mathrm{shape}(m)`을 주고, 정리 8.4가 이를 $`\mathrm{shapeOf}\ Γ\ e=\mathrm{some}(\mathrm{shape}(m))`으로 바꾼다. 이는 $`\mathrm{none}`이 아니다. 따라서 결과는 오류다. □

정리 8.7의 Lean 증명에서 각 경우는 정리 3.3처럼 `cases … with`로 자식의 결과를 나눈다. 덧셈의 경우에는 `change`가 가정을 `addMatrices a b = .ok m`으로 다시 적는다. 이어서 `by_cases`가 보조정리 2.3의 두 부분 가운데 하나를 고른다. 모양이 다른 갈래에서는 `h`가 오류와 `.ok m`을 같다고 하므로 `cases h`가 그 갈래를 닫는다.

```lean (name := complete)
theorem complete {Γ : ShapeEnv} {ρ : Env} {e : Expr} {m : Matrix}
    (hfit : Fits Γ ρ) (h : eval ρ e = .ok m) : HasShape Γ e (shape m) := by
  induction e generalizing m with
  | lit n =>
    cases h
    exact .lit n
  | var x =>
    cases h
    rw [hfit x]
    exact .var x
  | trans c ih =>
    cases hc : eval ρ c with
    | error d => rw [eval_trans, hc] at h; cases h
    | ok n =>
      rw [eval_trans, hc] at h
      cases h
      exact .trans (ih hc)
  | add l r ihl ihr =>
    cases hl : eval ρ l with
    | error d => rw [eval_add, hl] at h; cases h
    | ok a =>
      cases hr : eval ρ r with
      | error d => rw [eval_add, hl, hr] at h; cases h
      | ok b =>
        rw [eval_add, hl, hr] at h
        change addMatrices a b = .ok m at h
        by_cases hab : a.rows = b.rows ∧ a.cols = b.cols
        · rw [addMatrices_ok a b hab.1 hab.2] at h
          cases h
          change HasShape Γ (.add l r) (shape a)
          have hs : shape b = shape a := by
            simp only [shape, hab.1, hab.2]
          have hb := ihr hr
          rw [hs] at hb
          exact .add (ihl hl) hb
        · rw [addMatrices_mismatch a b hab] at h
          cases h

theorem shapeOf_none {Γ : ShapeEnv} {ρ : Env} {e : Expr}
    (hfit : Fits Γ ρ) (h : shapeOf Γ e = none) : ∃ d, eval ρ e = .error d := by
  cases he : eval ρ e with
  | error d => exact ⟨d, rfl⟩
  | ok m =>
    have hs := hasShape_iff.mp (complete hfit he)
    rw [h] at hs
    cases hs
```

두 결과 모두 환경이 맞아야 한다. $`Γ_A`는 $`E`를 통과시키지만, $`E`는 $`ρ_D`에서 실패한다. $`ρ_D`의 $`x`는 2×3이 아니라 3×1이므로 이 환경은 $`Γ_A`에 맞지 않고, 따라서 모순이 없다. Lean에서 `h "x"`는 이름 $`x`에 관한 등식이다. `revert` 뒤에 `decide`가 두 모양을 계산해 이를 반박한다.

```lean (name := notFits)
example : ¬ Fits ΓA ρD := by
  intro h
  have hx := h "x"
  revert hx
  decide
```

검사와 실행이 정확히 맞물리는 것은 이 작은 언어의 성질이다. 식의 모든 부분식이 평가되므로, 모든 덧셈에 도달해 그 모양을 비교한다. 조건문이 있는 언어에서는 실행이 한 갈래만 지나는 반면 검사는 두 갈래를 모두 살펴야 한다. 그러면 안전한 검사는 모양이 틀린 갈래가 실행되지 않는 프로그램도 일부 거부한다. 나눗셈이 있는 언어에서는 실행이 성분 때문에 실패할 수 있고, 모양만 보는 검사는 이를 볼 수 없다.

# 최적화와 코드 생성은 모양을 지킨다
%%%
tag := "shapes-preserved"
%%%

7장의 컴파일러는 프로그래머가 쓴 식을 그대로 실행하지 않는다. 식을 최적화하고 생성 코드를 실행한다. $`e`에 대한 보장은 두 단계를 거쳐도 살아남아야 쓸모가 있다.

*정리 8.9 (최적화는 모양을 지킨다).* $`Γ⊢e:s`이면 $`Γ⊢\mathrm{opt}(e):s`이다.

진술에는 환경이 나오지 않는다. 이 정리는 $`Γ`에 맞는 환경에서 평가하여 정리 5.3, 8.6, 8.7로부터 얻을 수도 있지만, 그러려면 그런 환경을 먼저 만들어야 한다. 직접 증명에는 규칙만 있으면 된다.

_증명._ $`Γ⊢e:s`에 대한 규칙 귀납으로 증명한다. Lit와 Var에서 $`\mathrm{opt}`는 잎을 바꾸지 않는다. Add에서는 $`\mathrm{opt}(l+r)=\mathrm{opt}(l)+\mathrm{opt}(r)`이고, 규칙 Add를 귀납가정에 적용한다. T에서는 정의 5.1에 따라 $`\mathrm{opt}(T(e))=\mathrm{cancelPair}(\mathrm{opt}(e))`이고, 귀납가정이 $`Γ⊢\mathrm{opt}(e):s`를 준다. 목표는 $`Γ⊢\mathrm{cancelPair}(\mathrm{opt}(e)):\mathrm{swap}(s)`이다.

* _$`\mathrm{opt}(e)=T(d)`이면_ $`\mathrm{cancelPair}`는 $`d`를 돌려준다. 역전에 따라 $`Γ⊢T(d):s`의 유도는 규칙 T로 끝나므로, $`Γ⊢d:s'`이고 $`s=\mathrm{swap}(s')`이다. 목표는 $`Γ⊢d:\mathrm{swap}(\mathrm{swap}(s'))`이고, $`\mathrm{swap}(\mathrm{swap}(s'))=s'`이다.
* _그 밖의 경우_ $`\mathrm{cancelPair}`는 $`\mathrm{opt}(e)`를 $`T`로 감싸고, 규칙 T가 $`Γ⊢T(\mathrm{opt}(e)):\mathrm{swap}(s)`를 준다. □

Lean에서는 `change`가 `opt (.trans _)`를 펼친 꼴인 `cancelPair (opt _)`를 드러낸다. `cases`는 `opt e` 같은 식이 아니라 변수를 나누므로, `generalize opt _ = c at ih`가 먼저 목표와 `ih`에서 `opt _`를 새 변수 `c`로 바꾼다. `trans d` 갈래에서 `cases ih`가 역전이다. 이어서 `simpa [cancelPair] using hd`가 `cancelPair`와 라이브러리의 simp 보조정리 `Prod.swap_swap`으로 목표와 `hd`를 단순화하고, 단순화한 `hd`로 목표를 닫는다.

```lean (name := opt_hasShape)
theorem opt_hasShape {Γ : ShapeEnv} {e : Expr} {s : Shape}
    (h : HasShape Γ e s) : HasShape Γ (opt e) s := by
  induction h with
  | lit m => exact .lit m
  | var x => exact .var x
  | add _ _ ihl ihr => exact .add ihl ihr
  | trans _ ih =>
    change HasShape Γ (cancelPair (opt _)) _
    generalize opt _ = c at ih
    cases c with
    | trans d =>
      cases ih with
      | trans hd => simpa [cancelPair] using hd
    | lit m => exact .trans ih
    | var x => exact .trans ih
    | add l r => exact .trans ih
```

코드 생성에는 모양에 관한 새 정리가 필요 없다. 정리 7.2가 이미 소스의 결과에서 생성 코드의 결과를 준다.

*따름정리 8.10 (검사를 통과한 코드는 안전하다).* $`ρ`가 $`Γ`에 맞고 $`Γ⊢e:s`이면, 모든 스택 $`t`에 대해 $`\mathrm{shape}(m)=s`인 어떤 $`m`으로 $`\mathrm{run}\ ρ\ (G(\mathrm{opt}(e)))\ t=\mathrm{ok}(m::t)`이다.

_증명._ 정리 8.9가 $`Γ⊢\mathrm{opt}(e):s`를 준다. 안전성이 $`\mathrm{shape}(m)=s`인 $`\mathrm{eval}\ ρ\ (\mathrm{opt}(e))=\mathrm{ok}(m)`을 주고, 정리 7.2가 이를 실행의 결과로 바꾼다. □

따름정리 7.3은 스택 부족만 배제했다. 검사를 통과한 식에 대해서는 따름정리 8.10이 모든 오류를 배제한다. 코드를 실행하기 전에 그 실행이 성공한다는 것과 스택 꼭대기에 어떤 모양을 남기는지를 안다.

```lean (name := compiled_safe)
theorem compiled_safe {Γ : ShapeEnv} {ρ : Env} {e : Expr} {s : Shape}
    (hfit : Fits Γ ρ) (h : HasShape Γ e s) (st : Stack) :
    ∃ m, run ρ (compile (opt e)) st = .ok (m :: st) ∧ shape m = s := by
  obtain ⟨m, hm, hs⟩ := safety hfit (opt_hasShape h)
  exact ⟨m, by rw [compile_stack, hm], hs⟩
```

7장의 시작 스택 $`[D]`에서 $`E`에 대해, 이 따름정리는 $`D` 위에 2×3 행렬을 약속한다. 7장은 이 코드를 손으로 실행해 $`[S,D]`를 얻었다.

```lean (name := compiledE)
example : ∃ m, run ρA (compile (opt bigE)) [D] = .ok [m, D] ∧ shape m = (2, 3) :=
  compiled_safe fitsA bigE_shape [D]
```

정적 *모양* 검사, 최적화, 큰걸음 평가, 스택 기계 실행이 복합 *식 나무* 위에서 불변량을 어떻게 차례로 넘겨주는지 확인하기 위해, 저장된 *스택* $`[D]`와 호출자의 *후속 코드* $`k=[\mathrm{transpose}]`를 두고 $`Γ_A`와 $`ρ_A`에서 $`e_{\star}=⟨B⟩+T(T(x+⟨B⟩))`(`nestedRaw = .add (.lit B) bigE`)를 따라가 보자. `opt`가 뿌리의 바깥 전치 두 겹만 벗기던 $`E`와 달리, $`e_{\star}`는 덧셈의 오른쪽 피연산자 안쪽에 이중 *전치*를 품고 있으며 컴파일된 코드는 도중에 스택 깊이 4까지 올라갔다가 $`k`에 제어를 넘긴다. 반대로 $`Γ_D`에서는 *명령*을 단 하나도 실행하기 전에 `shapeOf ΓD nestedRaw`가 `none`을 돌려준다.

:::table +header
*
  * 단계
  * $`e_{\star}`의 표현
  * 적용 정리
  * 이 단계에서 보장되는 불변량
*
  * 1. 소스 모양 검사
  * `nestedRaw = .add (.lit B) bigE` (마디 7개)
  * `HasShape.add`
  * 행렬 성분을 읽지 않고 `HasShape ΓA nestedRaw (2, 3)` 유도
*
  * 2. 최적화 중간 표현 패스
  * `opt nestedRaw = nested` (`⟨B⟩ + (x + ⟨B⟩)`, 마디 5개)
  * `opt_hasShape` (정리 8.9)
  * `HasShape ΓA (opt nestedRaw) (2, 3)` 및 `NoPair (opt nestedRaw)`
*
  * 3. 큰걸음 평가
  * `Fits ΓA ρA` 아래의 `eval ρA (opt nestedRaw)`
  * `safety` (정리 8.6)
  * `shape (B + S) = (2, 3)`이고 행이 $`[[0,1,2],[3,4,5]]`인 `.ok (B + S)`
*
  * 4. 스택 실행 `++ k`
  * `[D]` 위의 `compile (opt nestedRaw) ++ [.transpose]`
  * `compiled_safe` + `run_append`
  * 생성 앞부분이 `[B + S, D]`를 남기고 후속 `[.transpose]`가 `[τ(B + S), D]`($`3\times 1` 위의 $`3\times 2`)를 생성
:::

```lean -keep
def nestedRaw : Expr := .add (.lit B) bigE

example : opt nestedRaw = nested := rfl

example : HasShape ΓA nestedRaw (2, 3) :=
  .add (.lit B) bigE_shape

example : shapeOf ΓD nestedRaw = none := rfl

example : ∃ m, run ρA (compile (opt nestedRaw)) [D] = .ok [m, D] ∧ shape m = (2, 3) :=
  compiled_safe fitsA (.add (.lit B) bigE_shape) [D]

#guard Chapter06.observeStack (run ρA (compile (opt nestedRaw) ++ [.transpose]) [D]) ==
  .ok [((3, 2), [[0, 3], [1, 4], [2, 5]]), ((3, 1), [[2], [1], [0]])]
```

# 더 나아가기
%%%
tag := "ch08-going-further"
%%%

본문은 따름정리 8.10에서 끝난다. 이 절은 검사가 실행이 보고할 오류까지 예측할 수 있는지, 그리고 실제 배열 언어의 모양 규칙에서는 규칙이 어떻게 달라지는지 살펴본다.

## 첫 오류 예측하기
%%%
tag := "static-first-error"
%%%

따름정리 8.8은 실행이 실패한다고 말하지만 어떤 오류로 실패하는지는 말하지 않는다. $`Γ_D`에서 $`E`의 검사는 $`\mathrm{none}`을 내지만, $`ρ_D`에서의 실행은 $`\mathrm{mismatch}(3×1,\,2×3)`을 보고한다. 검사도 같은 쌍을 보고할 수 있다. 검사의 결과를 모양이거나 정의 2.2의 오류로 두고, 서로 다른 두 모양 $`p`와 $`q`의 덧셈이 $`\mathrm{error}(\mathrm{mismatch}(p,q))`를 내게 하면 된다.

보고할 오류가 생기면 자식의 순서가 다시 중요해진다. §2.6.2의 식 `competing`, 곧 $`(x+y)+(T(x)+y)`를 $`Γ_A`에서 보자. 왼쪽 덧셈은 $`\mathrm{mismatch}(2×3,\,3×1)`로, 오른쪽 덧셈은 $`\mathrm{mismatch}(3×2,\,3×1)`로 실패한다. 덧셈의 왼쪽 자식을 먼저 살피는 검사는 첫 쌍을 보고하며, 이는 $`ρ_A`에서 `eval`이 보고하는 오류다. 오른쪽 자식을 먼저 살피는 검사는 둘째 쌍을 보고한다.

원하는 정리, 곧 모든 맞는 환경에서 검사가 값의 모양이나 실행의 첫 오류를 낸다는 정리는 왼쪽을 먼저 보는 검사만 만족할 수 있다. 그 증명은 정리 8.7과 같은 귀납이며, 자식이 넘겨주는 오류마다 경우가 하나씩 늘어난다. 과제 [C08-ERROR](chapter-08/index.html#C08-ERROR)에서 이 증명을 완성한다.

## 브로드캐스팅과 행렬곱
%%%
tag := "other-shape-rules"
%%%

규칙 Add는 정의 2.1처럼 같은 모양을 요구한다. NumPy와 JAX는 그 대신 브로드캐스팅을 한다. 두 모양을 축마다 비교하여, 각 축에서 두 길이가 같거나 한쪽이 1이어야 하고, 결과는 다른 쪽 길이를 가진다. 이런 덧셈의 규칙은 두 피연산자에 한 모양을 요구하는 대신 결과의 모양을 계산한다.

행렬곱은 안쪽 길이가 맞아야 하고 바깥쪽 길이를 남긴다.

$$`\dfrac{Γ⊢e_1:(r,k)\quad Γ⊢e_2:(k,c)}{Γ⊢e_1\mathbin{@}e_2:(r,c)}\;\textsf{MatMul}`

어느 규칙이든 결과의 모양은 피연산자 모양의 함수다. 정의 8.1에는 절이 하나, 정리 8.4에는 경우가 하나 늘어난다. 안전성에는 값에 관한 새 사실 하나가 필요하다. 그런 모양의 피연산자에서 연산이 성공하고, 계산한 모양의 행렬을 돌려준다는 사실이다. 이 사실이 보조정리 2.3 (a)의 역할을 하고, 완전성에는 보조정리 2.3 (b)에 해당하는 사실이 필요하다.

# 요약
%%%
tag := "ch08-summary"
number := false
%%%

이 장의 번호 붙은 정의와 결과는 다음과 같다.

:::table +header
*
  * 번호
  * 진술
  * Lean 이름
*
  * 정의 8.1
  * $`\mathrm{shapeOf}\ Γ\ e`는 $`Γ`가 이름에 준 모양에서 $`\mathrm{some}(s)`를 계산하고, 덧셈이 서로 다른 두 모양을 만나면 $`\mathrm{none}`을 낸다.
  * `Shape`, `ShapeEnv`, `shapeOf`
*
  * 정의 8.2
  * $`Γ⊢e:s`는 규칙 Lit, Var, T, Add로 유도한다. Add는 두 피연산자에 한 모양을 요구한다.
  * `HasShape`
*
  * 정의 8.3
  * 모든 이름 $`x`에 대해 $`\mathrm{shape}(ρ(x))=Γ(x)`이면 $`ρ`는 $`Γ`에 맞는다.
  * `Fits`
*
  * 정리 8.4
  * $`Γ⊢e:s`일 필요충분조건은 $`\mathrm{shapeOf}\ Γ\ e=\mathrm{some}(s)`이다.
  * `hasShape_iff`
*
  * 따름정리 8.5
  * 식은 $`Γ`에서 모양을 많아야 하나 가진다.
  * `hasShape_unique`
*
  * 정리 8.6
  * $`ρ`가 $`Γ`에 맞고 $`Γ⊢e:s`이면, $`e`는 $`ρ`에서 $`\mathrm{shape}(m)=s`인 $`\mathrm{ok}(m)`으로 평가된다.
  * `safety`
*
  * 정리 8.7
  * $`ρ`가 $`Γ`에 맞고 $`e`가 $`\mathrm{ok}(m)`으로 평가되면 $`Γ⊢e:\mathrm{shape}(m)`이다.
  * `complete`
*
  * 따름정리 8.8
  * $`ρ`가 $`Γ`에 맞고 $`\mathrm{shapeOf}\ Γ\ e=\mathrm{none}`이면, $`e`는 $`ρ`에서 오류로 평가된다.
  * `shapeOf_none`
*
  * 정리 8.9
  * 최적화는 모양을 지킨다. $`Γ⊢e:s`이면 $`Γ⊢\mathrm{opt}(e):s`이다.
  * `opt_hasShape`
*
  * 따름정리 8.10
  * $`ρ`가 $`Γ`에 맞고 $`Γ⊢e:s`이면, $`G(\mathrm{opt}(e))`는 모든 시작 스택에 모양이 $`s`인 행렬을 올려놓는다.
  * `compiled_safe`
:::

핵심 정리는 5장과 7장의 정리도 쓰는 표준 공리 `propext`에만 기댄다. 이 장은 공리를 새로 더하지 않는다.

```lean (name := axioms)
#print axioms hasShape_iff
#print axioms hasShape_unique
#print axioms safety
#print axioms complete
#print axioms shapeOf_none
#print axioms opt_hasShape
#print axioms compiled_safe
```

```leanOutput axioms
'Chapter08.hasShape_iff' depends on axioms: [propext]
```

```leanOutput axioms
'Chapter08.hasShape_unique' depends on axioms: [propext]
```

```leanOutput axioms
'Chapter08.safety' depends on axioms: [propext]
```

```leanOutput axioms
'Chapter08.complete' depends on axioms: [propext]
```

```leanOutput axioms
'Chapter08.shapeOf_none' depends on axioms: [propext]
```

```leanOutput axioms
'Chapter08.opt_hasShape' depends on axioms: [propext]
```

```leanOutput axioms
'Chapter08.compiled_safe' depends on axioms: [propext]
```

이 장의 Lean 구성 요소를 절 순서로 적는다. 마지막 열은 그 구성 요소가 이 장에서 새로 나왔는지, 앞 장의 것을 새로운 방식으로 응용했는지를 말한다.

:::table +header
*
  * 구성 요소
  * 하는 일
  * 상태
*
  * `Option`, `some`, `none`, `Option.map f`
  * 없을 수도 있는 값이다. `Option.map f`는 `some` 안에 `f`를 적용하고 `none`은 그대로 둔다.
  * 새로 나옴
*
  * `match a, b with`
  * 두 값을 한꺼번에 매칭한다. 패턴 `_, _`는 앞 패턴들이 남긴 모든 조합을 받는다.
  * 새로 나옴
*
  * `abbrev` 너머의 `Prod.swap`
  * 라이브러리의 쌍 맞바꾸기다. `s.swap`은 `abbrev Shape := Nat × Nat`을 거쳐 이 함수를 찾고, simp 보조정리 `Prod.swap_swap`도 함께 따라온다.
  * 새로 나옴
*
  * 귀납 술어에 대한 `cases h`
  * 역전이다. 결론이 `h`에 맞는 생성자만 남고, 그 전제가 가정이 된다.
  * 3장, §8.2와 §8.6에서 응용
*
  * `refine ⟨w, ?_, ?_⟩`
  * 존재 명제의 증인을 바로 주고 각 `?_`를 목표로 남긴다.
  * 새로 나옴
*
  * `congrArg Prod.fst h`
  * 쌍 사이의 등식에서 양변의 첫 성분을 꺼낸다.
  * 7장, §8.4에서 쌍에 응용
*
  * `generalize t = c at h`
  * 목표와 `h`에서 식 `t`를 새 변수 `c`로 바꾸어 `cases c`가 나눌 수 있게 한다.
  * 새로 나옴
*
  * `simpa [lemmas] using h`
  * 같은 보조정리로 목표와 `h`를 단순화하고, 단순화한 `h`로 목표를 닫는다.
  * 새로 나옴
:::

::::proofExercise "칠판 종합 연습 — 안전성 결론에서 shape m = s를 빼면 왜 Add 갈래가 막히는가"
누군가 결론에서 `shape m = s`를 뺀 더 약한 안전성 명제 `weak_safety : Fits Γ ρ → HasShape Γ e s → ∃ m, eval ρ e = .ok m`만 세우고 `HasShape Γ e s`에 대한 규칙 귀납으로 직접 증명하려 한다고 하자. `add` 갈래에 주어지는 귀납가정과 목표를 적고 왜 증명을 끝낼 수 없는지 보여라.

1. `add` 갈래에는 전제 `hl : HasShape Γ l s`, `hr : HasShape Γ r s`와 함께 두 개의 약한 귀납가정 `ihl : ∃ a, eval ρ l = .ok a` 및 `ihr : ∃ b, eval ρ r = .ok b`만 주어진다.
2. `ihl`과 `ihr`을 풀면 행렬 `a`, `b`를 얻어 `eval ρ (l.add r) = addMatrices a b`까지 줄어들며, `addMatrices_ok`를 적용하려면 `a.rows = b.rows ∧ a.cols = b.cols`가 필요하다.
3. 그러나 `ihl`과 `ihr` 어디에도 `shape a = s`나 `shape b = s`가 기록되어 있지 않다! `HasShape Γ l s`와 `eval ρ l = .ok a`만으로는 `eval ρ l = .ok a`와 나란히 `shape a = s`를 함께 증명해 두지 않는 한 `shape a`와 `s`를 연결할 방법이 없다. 결론을 `∃ m, eval ρ e = .ok m ∧ shape m = s`로 강화해야 귀납가정이 그 연결 고리를 자동으로 운반한다!
::::

# 더 읽을거리
%%%
tag := "ch08-further"
number := false
%%%

* Benjamin C. Pierce, _Types and Programming Languages_, MIT Press, 2002, 8장 “Typed Arithmetic Expressions”, §8.3 “Safety = Progress + Preservation”. 작은걸음 의미론에서의 안전성으로, 진행과 보존이라는 두 보조정리로 나뉜다.
* Tobias Nipkow, Gerwin Klein, [_Concrete Semantics with Isabelle/HOL_](https://concrete-semantics.org/), Springer, 2014, §9.1 “Typed IMP”. 문장이 있는 언어의 타입 체계와, 증명 보조기로 증명한 그 건전성.
* JAX 개발자, [`jax.eval_shape`](https://docs.jax.dev/en/latest/_autosummary/jax.eval_shape.html), JAX 문서. 함수를 추적하여, 데이터에 대한 계산 없이 결과의 모양과 원소 타입을 계산한다.
* NumPy 개발자, [Broadcasting](https://numpy.org/doc/stable/user/basics.broadcasting.html), NumPy 사용자 안내서. §8.7.2가 설명한, 모양이 다른 배열을 더하는 규칙.

# 연습
%%%
tag := "ch08-exercises"
number := false
%%%

모양을 손으로 추론하고, §8.2의 규칙에 관한 짧은 Lean 증명을 하는 문제다. 값을 채우기 전에 각 모양을 종이에서 추론한다. 시작 파일을 복사하고 확인 명령을 실행하는 방법은 [1장 연습](chapter-01/index.html#ch01-exercises) 첫머리에 있다.

## C08-INFER · 손으로 구하는 모양 ★
%%%
tag := "C08-INFER"
%%%

§7.2의 식 $`\mathrm{nested}=⟨B⟩+(x+⟨B⟩)`에는 덧셈이 두 개 있다. §8.1의 표처럼 $`Γ_A`와 $`Γ_D`에서 각 부분식의 모양을 종이에 추론하고, 검사가 실패하는 덧셈에 표시한다. 그런 다음 `nestedOnA`와 `nestedOnD`를 `shapeOf`의 결과로 채우고, `transSumOnA`를 $`Γ_A`에서 $`T(x)+T(⟨B⟩)`에 대한 결과로 채운다.

```
cp -n exercises/08/C08-INFER.lean MyC08Infer.lean
python3 check_exercise.py C08-INFER MyC08Infer.lean
```

힌트: 잎에서 위로 올라간다. $`Γ_D`에서는 안쪽 덧셈을 먼저 정한다. 바깥 덧셈은 그 결과를 쓴다.

[풀이 ↓](chapter-08/index.html#sol-C08-INFER)

## C08-RULES · 유도 쓰기 ★★
%%%
tag := "C08-RULES"
%%%

`nested_shape`는 $`Γ_A⊢\mathrm{nested}:2×3`을, `transSum_shape`는 $`Γ_A⊢T(x)+T(⟨B⟩):3×2`를 진술한다. §8.2가 $`E`에 대해 한 것처럼 각 유도 나무를 먼저 종이에 그리고, `bigE_shape`를 본보기로 삼아 `HasShape`의 생성자로 만든 항으로 적는다. 끝으로 `bigE_shape` 다음의 예가 $`x+⟨B⟩`에 대해 한 것처럼, 역전으로 $`\mathrm{nested}`가 $`Γ_D`에서 모양을 갖지 않음을 보인다(`nested_no_shape`).

```
cp -n exercises/08/C08-RULES.lean MyC08Rules.lean
python3 check_exercise.py C08-RULES MyC08Rules.lean
```

힌트: 전제들의 유도에 적용한 생성자는 결론의 유도이므로, 항은 나무와 같은 모양으로 겹친다. `nested_no_shape`에서 첫 `cases`는 바깥 Add의 전제를 주고, 실패는 안쪽 Add에 있다.

[풀이 ↓](chapter-08/index.html#sol-C08-RULES)

## C08-UNIQUE · 규칙에서 얻는 유일성 ★★
%%%
tag := "C08-UNIQUE"
%%%

따름정리 8.5는 정리 8.4에서 유일성을 얻었다. 정리 8.4 없이, 첫 유도에 대한 규칙 귀납으로 규칙만 써서 이를 다시 증명한다(`unique_by_rules`). 각 경우에 증명이 네 규칙의 어떤 성질을 쓰는지 종이에 적는다.

```
cp -n exercises/08/C08-UNIQUE.lean MyC08Unique.lean
python3 check_exercise.py C08-UNIQUE MyC08Unique.lean
```

힌트: 귀납가정은 모든 둘째 모양에 대해 성립해야 하므로 `generalizing`으로 $`s_2`를 일반화한다(6장 §6.5에서 처음 도입했고 7장의 `compile_stack`에서 시작 스택을 일반화할 때 썼다). 각 경우에서 `cases h₂`는 역전이다. 그 꼴의 식에 대한 유도를 끝낼 수 있는 규칙은 하나뿐이다.

[풀이 ↓](chapter-08/index.html#sol-C08-UNIQUE)

# 과제
%%%
tag := "ch08-homework"
number := false
%%%

C08-SAFE 과제는 2장의 오른쪽 먼저 평가기에 대해 안전성을 증명하고, C08-ERROR 과제는 검사의 `none`을 실행이 보고하는 오류로 바꾼다. C08-SCALE 과제는 모양 규칙을 스칼라곱으로 넓힌다. 시작 파일의 복사와 확인은 연습과 같다.

## C08-SAFE · 오른쪽 먼저 평가의 안전성 ★★
%%%
tag := "C08-SAFE"
%%%

§2.6.3의 `evalRight`는 덧셈의 오른쪽 자식을 먼저 평가한다. 이에 대한 안전성을 증명한다(`safe_right`). 시작 파일에 Lit, Var, T 경우가 있으므로 Add 경우만 남는다. 이어서 종이에 답한다. §8.7.1은 두 순서가 서로 다른 오류를 보고함을 보였다. 그런데 왜 안전성에서는 순서가 상관없을 수밖에 없는가?

```
cp -n exercises/08/C08-SAFE.lean MyC08Safe.lean
python3 check_exercise.py C08-SAFE MyC08Safe.lean
```

힌트: §8.4의 표를 따른다. `evalRight`에는 `eval_add` 같은 등식이 없으므로, T 경우처럼 `simp only [evalRight, ha, hb]`가 이를 펼치고 두 결과를 대입한다. `addMatrices`가 어느 행렬을 먼저 받는지 확인한다.

[풀이 ↓](chapter-08/index.html#sol-C08-SAFE)

## C08-ERROR · 첫 오류를 예측하는 검사 ★★★
%%%
tag := "C08-ERROR"
%%%

§8.7.1은 결과가 모양이거나 정의 2.2의 오류인 검사를 설명했다. `check`의 덧셈 절을 쓴다. 왼쪽 자식이 실패하면 이 절은 그 오류를 보고하고, 그렇지 않고 오른쪽 자식이 실패하면 그 오류를 보고한다. 두 자식의 모양이 $`p`와 $`q`이면, $`p=q`일 때 $`p`를, 아니면 $`\mathrm{mismatch}(p,q)`를 낸다. 그런 다음 모든 맞는 환경에서 검사가 값의 모양이나 실행의 오류를 낸다는 것을 증명한다(`check_eval`). 오른쪽 자식을 먼저 살피는 검사가 $`Γ_A`에서 `competing`에 대해 무엇을 보고하는지, 그리고 왜 그 검사는 `check_eval`을 만족할 수 없는지 종이에 적는다.

```
cp -n exercises/08/C08-ERROR.lean MyC08Error.lean
python3 check_exercise.py C08-ERROR MyC08Error.lean
```

힌트: $`e`에 대한 귀납을 쓴다. Add 경우에서는 `check`의 정의, 두 귀납가정, `eval_add`로 고쳐 쓴 뒤 `cases eval ρ l`과 `cases eval ρ r`로 나눈다. 마지막 경우에서는 정리 8.7처럼 `by_cases`로 보조정리 2.3의 조건을 나눈다. `if`의 조건을 알면 `simp only [h, ↓reduceIte]`가 그 갈래를 고른다.

[풀이 ↓](chapter-08/index.html#sol-C08-ERROR)

## C08-SCALE · 스칼라곱의 모양 ★★
%%%
tag := "C08-SCALE"
%%%

이 과제는 2장의 `SExpr`와 `seval`로 스칼라곱 줄기를 잇는다. `sshapeOf`와 `SHasShape`는 정의 8.1과 8.2를 $`a·e`로 넓히고, 새 규칙 Scale은 $`a·e`에 $`e`의 모양을 준다. `sshapeOf`의 새 절을 채우고, 넓힌 언어에 대해 안전성을 증명한다(`ssafety`). 끝으로 `zeroScaledOnD`를 $`Γ_D`에서 $`0·(x+⟨B⟩)`의 모양으로 채우고, 이것이 [C07-SCALE](chapter-07/index.html#C07-SCALE)의 `zeroOnD`와 어떻게 맞는지 한 문장으로 적는다.

```
cp -n exercises/08/C08-SCALE.lean MyC08Scale.lean
python3 check_exercise.py C08-SCALE MyC08Scale.lean
```

힌트: `ssafety`의 새 경우는 T 경우와 같은 모양이고, `eval_trans` 자리에 `seval_scale`을 쓴다. 정의상 `scaleMatrix a m`은 `m`의 행과 열을 가지므로, 그 모양은 `m`의 모양이다.

[풀이 ↓](chapter-08/index.html#sol-C08-SCALE)

# 풀이
%%%
tag := "ch08-solutions"
number := false
%%%

각 풀이의 Lean 블록은 시작 파일의 `sorry`를 채운다. 시작 파일 첫머리의 `import`와 `open` 줄 뒤에 두면 확인 명령을 통과한다.

## C08-INFER
%%%
tag := "sol-C08-INFER"
%%%

$`Γ_A`에서 안쪽 덧셈 $`x+⟨B⟩`는 두 2×3 모양을 더해 모양 2×3을 가지고, 바깥 덧셈도 그렇다. $`Γ_D`에서 안쪽 덧셈은 3×1과 2×3을 만나 $`\mathrm{none}`을 내므로, 바깥 덧셈은 모양을 비교하지 않고 $`\mathrm{none}`을 낸다. $`Γ_A`에서 $`T(x)+T(⟨B⟩)`는 두 전치가 모두 2×3을 3×2로 바꾸므로, 합의 모양은 3×2다.

```lean -keep
def nestedOnA : Option Shape := some (2, 3)

def nestedOnD : Option Shape := none

def transSumOnA : Option Shape := some (3, 2)
```

## C08-RULES
%%%
tag := "sol-C08-RULES"
%%%

`nested_shape`의 유도는 Add로 끝나고, 그 전제는 $`⟨B⟩`에 대한 Lit와 §8.2의 $`x+⟨B⟩` 유도다. `transSum_shape`에서는 Add의 두 전제가 모두 T로 끝나고, Lean은 $`\mathrm{swap}(2,3)`이 3×2임을 계산으로 확인한다. `nested_no_shape`에서 첫 `cases`는 바깥 Add의 전제를, `cases hr`는 안쪽 Add의 전제를 주고, 마지막 두 `cases`는 $`Γ_D(x)`이면서 $`B`의 모양인 모양을 찾지 못한다.

```lean -keep
theorem nested_shape : HasShape ΓA nested (2, 3) :=
  .add (.lit B) (.add (.var "x") (.lit B))

theorem transSum_shape :
    HasShape ΓA (.add (.trans (.var "x")) (.trans (.lit B))) (3, 2) :=
  .add (.trans (.var "x")) (.trans (.lit B))

theorem nested_no_shape (s : Shape) : ¬ HasShape ΓD nested s := by
  intro h
  cases h with
  | add hl hr =>
    cases hr with
    | add hx hb =>
      cases hx
      cases hb
```

## C08-UNIQUE
%%%
tag := "sol-C08-UNIQUE"
%%%

각 경우는 둘째 유도를 역전한다. 잎에서는 규칙이 모양을 정하므로 두 모양이 같다. $`T(e)`에서는 두 유도가 모두 T로 끝나고, 귀납가정이 $`e`의 두 모양을 같게 하므로 그 swap도 같다. $`l+r`에서는 두 유도가 모두 Add로 끝나고, $`l`에 대한 귀납가정만으로 충분하다. 증명은 규칙의 두 성질을 쓴다. 식의 꼴마다 규칙이 정확히 하나 있고, 각 규칙은 전제의 모양에서 자기 모양을 계산한다.

```lean -keep
theorem unique_by_rules {Γ : ShapeEnv} {e : Expr} {s₁ s₂ : Shape}
    (h₁ : HasShape Γ e s₁) (h₂ : HasShape Γ e s₂) : s₁ = s₂ := by
  induction h₁ generalizing s₂ with
  | lit m =>
    cases h₂
    rfl
  | var x =>
    cases h₂
    rfl
  | trans _ ih =>
    cases h₂ with
    | trans h => rw [ih h]
  | add _ _ ihl _ =>
    cases h₂ with
    | add hl _ => exact ihl hl
```

## C08-SAFE
%%%
tag := "sol-C08-SAFE"
%%%

Add 경우는 정리 8.6의 Add 경우와 같다. `evalRight`의 마지막 줄이 왼쪽 피연산자를 먼저 두므로, `simp only [evalRight, ha, hb]`는 `evalRight`를 `addMatrices a b`로 바꾼다. 검사를 통과한 식에서는 어느 자식도 실패하지 않으므로 안전성에서는 순서가 상관없을 수밖에 없다. 두 순서 모두 같은 두 값과 같은 합을 계산한다. 순서는 어떤 오류를 보고할지만 정하고, 안전성은 모든 오류를 배제한다.

```lean -keep
theorem safe_right {Γ : ShapeEnv} {ρ : Env} {e : Expr} {s : Shape}
    (hfit : Fits Γ ρ) (h : HasShape Γ e s) :
    ∃ m, evalRight ρ e = .ok m ∧ shape m = s := by
  induction h with
  | lit m => exact ⟨m, rfl, rfl⟩
  | var x => exact ⟨ρ x, rfl, hfit x⟩
  | trans _ ih =>
    obtain ⟨m, hm, hs⟩ := ih
    refine ⟨transpose m, ?_, ?_⟩
    · simp only [evalRight, hm]
      rfl
    · rw [← hs]
      rfl
  | add _ _ ihl ihr =>
    obtain ⟨a, ha, hsa⟩ := ihl
    obtain ⟨b, hb, hsb⟩ := ihr
    have hab : shape a = shape b := hsa.trans hsb.symm
    have hr : a.rows = b.rows := congrArg Prod.fst hab
    have hc : a.cols = b.cols := congrArg Prod.snd hab
    refine ⟨sumMatrix a b hr hc, ?_, hsa⟩
    simp only [evalRight, ha, hb]
    exact addMatrices_ok a b hr hc
```

## C08-ERROR
%%%
tag := "sol-C08-ERROR"
%%%

이 절은 `eval`이 자식을 살피는 순서대로, 먼저 왼쪽 자식의 오류를, 다음에 오른쪽 자식의 오류를 매칭한다. `check_eval`에서 잎은 `rfl`이나 `Fits`로 끝난다. T 경우에서는 `cases eval ρ c`가 양변을 한꺼번에 나눈다. Add 경우에서는 두 `cases` 뒤에 비교만 남고, 보조정리 2.3과 `by_cases`가 두 결과를 모두 준다. 불일치 갈래에서 두 오류가 같은 것은 `addMatrices`가 같은 순서로 쌍을 보고하기 때문이다.

오른쪽 자식을 먼저 살피는 검사는 $`Γ_A`에서 `competing`에 대해 $`\mathrm{mismatch}(3×2,\,3×1)`을 보고하지만, $`ρ_A`에서 `eval`은 $`\mathrm{mismatch}(2×3,\,3×1)`을 보고한다. $`ρ_A`는 $`Γ_A`에 맞으므로, 그 검사에 대해 `check_eval`은 성립하지 않는다.

```lean -keep
def check (Γ : ShapeEnv) : Expr → Except EvalError Shape
  | .lit m => .ok (shape m)
  | .var x => .ok (Γ x)
  | .trans e =>
    match check Γ e with
    | .ok s => .ok s.swap
    | .error d => .error d
  | .add l r =>
    match check Γ l, check Γ r with
    | .error d, _ => .error d
    | .ok _, .error d => .error d
    | .ok p, .ok q => if p = q then .ok p else .error (.shapeMismatch p q)

theorem check_eval {Γ : ShapeEnv} {ρ : Env} (hfit : Fits Γ ρ) (e : Expr) :
    check Γ e =
      match eval ρ e with
      | .ok m => .ok (shape m)
      | .error d => .error d := by
  induction e with
  | lit m => rfl
  | var x =>
    simp only [check, eval]
    rw [hfit x]
  | trans c ih =>
    rw [check, ih, eval_trans]
    cases eval ρ c <;> rfl
  | add l r ihl ihr =>
    rw [check, ihl, ihr, eval_add]
    cases eval ρ l with
    | error d => rfl
    | ok a =>
      cases eval ρ r with
      | error d => rfl
      | ok b =>
        change _ = (match addMatrices a b with
          | .ok m => (.ok (shape m) : Except EvalError Shape)
          | .error d => .error d)
        by_cases hab : a.rows = b.rows ∧ a.cols = b.cols
        · rw [addMatrices_ok a b hab.1 hab.2]
          have h : shape a = shape b := by simp only [shape, hab.1, hab.2]
          simp only [h, ↓reduceIte]
          rw [← h]
          rfl
        · rw [addMatrices_mismatch a b hab]
          have h : shape a ≠ shape b := by
            intro h
            exact hab ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
          simp only [h, ↓reduceIte]
```

## C08-SCALE
%%%
tag := "sol-C08-SCALE"
%%%

새 절은 $`a·e`에 $`e`의 모양을 준다. `ssafety`의 Scale 경우는 자식의 증인 $`m`을 받고, 정의상 `scaleMatrix a m`은 $`m`의 모양을 가지므로 `hs`가 둘째 성분이 된다. 나머지 경우는 `eval` 자리에 `seval`을 쓴 정리 8.6의 경우들이다. $`Γ_D`에서 $`0·(x+⟨B⟩)` 안의 덧셈은 3×1과 2×3을 만나므로 `zeroScaledOnD`는 $`\mathrm{none}`이다. 이는 C07-SCALE 과제의 `zeroOnD`와 맞는다. 그 코드는 인수 0이 어떤 행렬에 닿기 전에, 같은 덧셈에서 $`\mathrm{mismatch}(3×1,\,2×3)`으로 실패한다.

```lean -keep
def sshapeOf (Γ : ShapeEnv) : SExpr → Option Shape
  | .lit m => some (shape m)
  | .var x => some (Γ x)
  | .trans e => (sshapeOf Γ e).map Prod.swap
  | .add l r =>
    match sshapeOf Γ l, sshapeOf Γ r with
    | some p, some q => if p = q then some p else none
    | _, _ => none
  | .scale _ e => sshapeOf Γ e

inductive SHasShape (Γ : ShapeEnv) : SExpr → Shape → Prop where
  | lit (m : Matrix) : SHasShape Γ (.lit m) (shape m)
  | var (x : String) : SHasShape Γ (.var x) (Γ x)
  | trans {e : SExpr} {s : Shape} : SHasShape Γ e s → SHasShape Γ (.trans e) s.swap
  | add {l r : SExpr} {s : Shape} :
      SHasShape Γ l s → SHasShape Γ r s → SHasShape Γ (.add l r) s
  | scale (a : Int) {e : SExpr} {s : Shape} : SHasShape Γ e s → SHasShape Γ (.scale a e) s

theorem ssafety {Γ : ShapeEnv} {ρ : Env} {e : SExpr} {s : Shape}
    (hfit : Fits Γ ρ) (h : SHasShape Γ e s) :
    ∃ m, seval ρ e = .ok m ∧ shape m = s := by
  induction h with
  | lit m => exact ⟨m, rfl, rfl⟩
  | var x => exact ⟨ρ x, rfl, hfit x⟩
  | trans _ ih =>
    obtain ⟨m, hm, hs⟩ := ih
    refine ⟨transpose m, ?_, ?_⟩
    · simp only [seval, hm]
      rfl
    · rw [← hs]
      rfl
  | add _ _ ihl ihr =>
    obtain ⟨a, ha, hsa⟩ := ihl
    obtain ⟨b, hb, hsb⟩ := ihr
    have hab : shape a = shape b := hsa.trans hsb.symm
    have hr : a.rows = b.rows := congrArg Prod.fst hab
    have hc : a.cols = b.cols := congrArg Prod.snd hab
    refine ⟨sumMatrix a b hr hc, ?_, hsa⟩
    simp only [seval, ha, hb]
    exact addMatrices_ok a b hr hc
  | scale a _ ih =>
    obtain ⟨m, hm, hs⟩ := ih
    refine ⟨scaleMatrix a m, ?_, hs⟩
    rw [seval_scale, hm]
    rfl

def zeroScaled : SExpr := .scale 0 (.add (.var "x") (.lit B))

def zeroScaledOnD : Option Shape := none
```

```lean -show
end Chapter08
```
