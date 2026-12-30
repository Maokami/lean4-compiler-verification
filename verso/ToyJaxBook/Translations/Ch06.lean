-- English SHA-256: 0cbb7eab9dc5d4d30a432d3c4788cb1910753a80010588cb1707930d31a1b9e5
-- Terminology SHA-256: 1d4dc35fb5471cf3c1c294e4a80c5f43a561db2a4f1ded3f6c146f062f5d9b83
import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Translations.Ch05

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "스택 기계와 순차 실행" =>
%%%
tag := "ch06"
file := "chapter-06"
%%%

:::chapterGuide
*이 장에서.* 행렬의 스택 위에서 명령을 하나씩 실행하는 기계를 정의하고, 명령열을 손으로 실행하고, 두 명령열을 차례로 실행하는 것이 이어 붙여 실행하는 것과 같음을 증명한다.

*선수 지식.* 1장, 2장, 5장.

*이어지는 내용.* 7장은 모든 식을 이 기계의 명령으로 옮기고, 그 번역이 값과 첫 오류를 지킴을 증명한다.
:::

*Lean 4* · [이 장의 Lean 파일](lean/Ch06.html) · [전체 Lean 소스](lean/index.html) · 모듈 `Chapter06` · 실습·과제 7문항 (`C06-OPERANDS`–`C06-DEPTH`)

:::keyTerms
용어 :: 기호 / Lean :: 뜻 :: 첫 등장
스택 :: $`s`, `Stack` :: 맨 위 행렬을 첫머리에 두어 중간값들을 보관하는 `List Matrix` :: §6.1–6.2
명령 :: `Instr`, `step` :: 스택 기계를 한 단계 움직이는 연산 (`.load`, `.push`, `.transpose`, `.add`) :: §6.2
명령열 :: $`p, q`, `run` :: `Except.bind` (`>>=`)로 앞에서부터 차례로 실행되는 `List Instr` :: §6.1, §6.3
스택 부족 :: `VMError.stackUnderflow n` :: 명령이 요구하는 `n`개보다 스택에 놓인 행렬이 적을 때 나는 기계 오류 :: §6.2
시작 스택 :: `stack : Stack` :: 실행이 출발하는 바닥 스택으로, 목록 귀납에서 `generalizing`으로 일반화됨 :: §6.4–6.5
:::

컴파일러는 식의 값을 계산하지 않는다. 명령을 하나씩 차례로 읽는 기계를 위해 명령을 써 줄 뿐이고, 그 기계에는 오르내릴 나무가 없다. 덧셈의 오른쪽 피연산자를 읽을 때 왼쪽 피연산자의 값은 이미 어딘가에 보관되어 있어야 한다.

*나무를 한 줄의 명령으로 읽을 때 중간값은 어디에 남는가?*

2장의 평가기가 이상화된 인터프리터라면, 이 장의 기계는 이상화된 프로세서다. 중간값은 스택에 둔다. 명령 하나의 실행(정의 6.1)과 명령열의 실행(정의 6.2)을 정의하고, 실행을 어느 두 명령 사이에서든 자를 수 있음을 증명한다(정리 6.3).

:::figureDiagram "ch06-stack-trace"
환경 `ρ_A`와 시작 스택 `[D]`에서 `G(E) = [load x, push B, add, transpose, transpose]`를 한 명령씩 따라가는 스택 기계 실행 추적. 그림 위의 탭을 눌러 각 단계의 스택을 확인해 보자.
:::

:::table +header
*
  * 비교 기준
  * 식 평가기 (`eval`, 2장)
  * 스택 기계 (`run`, 6장)
*
  * 프로그램 표현
  * 중첩된 구문 식 나무 `Expr`
  * 평평한 선형 명령 리스트 `List Instr`
*
  * 중간 행렬이 머무는 곳
  * 재귀 호출 동안 Lean 자체의 호출 스택에 암묵적으로 보관
  * `Stack = List Matrix`의 첫머리(`b :: a :: rest`)에 명시적으로 보관
*
  * 가능한 오류 종류
  * `EvalError.shapeMismatch p q` 하나뿐
  * 평가 오류 `VMError.eval d` *또는* 스택 부족 `VMError.stackUnderflow n`
*
  * 합성 법칙
  * 부분식 바인드 `(eval ρ l).bind ...`
  * 순차 분할 `run ρ (p ++ q) s = (run ρ p s >>= run ρ q)` (`run_append`)
:::

이 장이 쓰는 앞 장의 결과는 다음과 같다.

:::table +header
*
  * 번호
  * 진술
  * Lean 이름
*
  * 정의 1.3
  * 환경은 모든 이름에 행렬을 하나씩 준다.
  * `Env`
*
  * 정리 1.5
  * 행렬을 두 번 전치하면 제자리다: $`τ(τ(m))=m`.
  * `transpose_twice`
*
  * 정의 2.1과 2.2
  * `addMatrices a b`는 모양이 같으면 원소별 합이고, 다르면 $`\mathrm{error}(\mathrm{mismatch}(p,q))`다. $`p`는 왼쪽 피연산자의 모양이다.
  * `addMatrices`, `EvalError`
*
  * §2.4
  * `observe`는 식의 결과를 모양과 행의 목록으로, 또는 오류 그대로 보인다.
  * `observe`
*
  * 정리 5.3
  * 모든 식 $`e`에 대해 $`\mathrm{opt}(e)≈e`다. $`\mathrm{opt}(E)=x+⟨B⟩`이므로 두 식은 모든 환경에서 값과 첫 오류가 같다.
  * `opt_equiv`
:::

```lean -show
namespace Chapter06

open Chapter01 (Matrix transpose transpose_twice view scaleMatrix)
open Chapter02 (Env EvalError addMatrices observe)
open Chapter04 (A B D ρA ρD sumExpr bigE)
```

# 중간값을 두는 곳
%%%
tag := "intermediate-values"
%%%

최적화한 식 $`x+⟨B⟩`를 명령 세 개로 쓰자. `load x`는 환경에서 $`x`의 값을 읽고, `push B`는 명령 자체에 적힌 행렬 $`B`를 가져오고, `add`는 두 값을 더한다. 앞의 두 명령은 각각 행렬 하나를 *스택*에 올리고, `add`는 둘을 내려 그 합을 다시 올린다. 명령은 스택과 환경만 보므로, `push B`가 실행되는 동안 $`x`의 값은 스택에서 기다려야 한다. 이렇게 만든 기계가 *스택 기계*다.

스택은 첫 원소가 꼭대기인 목록으로 쓴다. $`[]`는 빈 스택이고, $`m::s`는 $`s` 위에 $`m`을 올린 스택이다. 그래서 $`[B,A]`는 $`B::A::[]`다. $`[B,A]`에서 `add`는 $`B`를 오른쪽 피연산자로, $`A`를 왼쪽 피연산자로 받는다. 왼쪽 값을 먼저 계산했으므로 아래에 있기 때문이다. 이 순서는 오류에서 드러난다. 2장은 왼쪽 모양을 먼저 보고하므로, 기계도 아래쪽 값을 `addMatrices`의 첫 인자로 넘겨야 한다.

관통 예는 4장과 5장의 것이다. $`ρ_A`는 $`x`를 $`A`로, $`ρ_D`는 $`x`를 $`D`로 보내고, 둘 다 나머지 이름은 모두 $`D`로 보낸다. 모든 이름에 값이 있으므로 `load`는 실패하지 않고, 어떤 명령도 환경을 바꾸지 않는다.

:::table +header
*
  * 행렬
  * 모양
  * 행
*
  * $`A`
  * 2×3
  * \[−2, −1, 0\], \[1, 2, 3\]
*
  * $`B`
  * 2×3
  * \[1, 1, 1\], \[1, 1, 1\]
*
  * $`D`
  * 3×1
  * \[2\], \[1\], \[0\]
*
  * $`S=A+B`
  * 2×3
  * \[−1, 0, 1\], \[2, 3, 4\]
:::

$`D`가 이미 들어 있는 스택에서 세 명령을 $`ρ_A`로 실행하자. `load x` 뒤의 스택은 $`[A,D]`이고, `push B` 뒤에는 $`[B,A,D]`다. `add`는 $`A`와 $`B`를 원소별로 더한다. 행은 $`[−2+1,−1+1,0+1]=[−1,0,1]`과 $`[1+1,2+1,3+1]=[2,3,4]`다. 결과는 $`[S,D]`이고, 아래의 $`D`는 한 번도 읽히지 않았다. 어떤 *시작 스택* $`s`에서도 같은 일이 일어난다.

$$`s → A::s → B::A::s → S::s`

식 $`E`에는 전치가 둘 더 있으므로 그 코드는 명령 다섯 개다. 위의 세 명령 뒤에 `transpose`가 두 번 온다. `transpose`는 꼭대기의 $`m`을 $`τ(m)`으로 바꾼다. $`[S,D]`에서 첫 전치는 $`[τ(S),D]`를 내고, 이때 $`τ(S)`의 행은 $`[−1, 2], [0, 3], [1, 4]`다. 두 번째 전치는 정리 1.5대로 $`[S,D]`를 되돌려 준다. 이런 명령의 목록이 *명령열*이다. 명령열도 스택처럼 첫 원소부터 읽는다.

$`⟨B⟩+(x+⟨B⟩)`처럼 중첩된 *식 나무*를 한 줄의 *명령* 목록으로 평탄화할 때, 레지스터 형태의 중간 표현에서 임시 변수 이름이 하던 일을 여기서는 *스택*이 대신 맡는다. $`t_1:=B`, $`t_2:=ρ(x)`, $`t_3:=B`, $`t_4:=t_2+t_3`, $`t_5:=t_1+t_4`처럼 임시 이름을 붙이고 뒤이은 대입이 $`t_1`을 덮어쓰지 않음을 증명하는 대신, 스택 기계는 살아 있는 중간값을 호출자의 *시작 스택* $`s` 위에 이름 없는 칸으로 쌓아 둔다. 안쪽 덧셈이 $`A`와 $`B`를 올렸다가 합 $`S`로 줄이는 동안 바깥 덧셈의 왼쪽 값 $`B`는 $`s` 바로 위에서 건드려지지 않은 채 기다린다. 실행 내내 *환경* $`ρ`는 읽기 전용 조회표로 고정되는 반면, 스택은 매 *명령*마다 선형으로 갱신된다.

:::table +header
*
  * 평탄화 단계
  * 임시 이름 관점
  * $`ρ_A`의 시작 스택 $`s` 위 스택 상태
*
  * 시작
  * 호출자 프레임 유지
  * $`s`
*
  * `push B` (바깥 왼쪽)
  * $`t_1 := B`
  * $`B :: s`
*
  * `load x` (안쪽 왼쪽)
  * $`t_2 := A` ($`t_1` 유지)
  * $`A :: B :: s`
*
  * `push B` (안쪽 오른쪽)
  * $`t_3 := B` ($`t_1, t_2` 유지)
  * $`B :: A :: B :: s`
*
  * `add` (안쪽 합)
  * $`t_4 := t_2 + t_3 = S` ($`t_1` 유지)
  * $`S :: B :: s`
*
  * `add` (바깥 합)
  * $`t_5 := t_1 + t_4 = B + S`
  * $`(B + S) :: s`
:::

# 명령 하나의 전이
%%%
tag := "instruction-step"
%%%

환경 $`ρ`에서 스택 $`s`에 명령 하나 $`i`를 실행하는 것을 $`\mathrm{step}\ ρ\ i\ s`로 쓴다. 결과 $`\mathrm{ok}(t)`는 “명령이 끝나고 $`t`를 남겼다”로, $`\mathrm{error}(d)`는 “$`d` 때문에 명령을 끝내지 못했다”로 읽는다. 잘못될 수 있는 경우는 둘이다. 스택에 값이 모자랄 수 있고, 덧셈이 서로 다른 두 모양을 만날 수 있다.

*정의 6.1 (명령과 한 걸음).* *명령*은 `load x`, `push m`, `transpose`, `add` 네 가지다. 스택은 행렬의 유한 목록이다. 기계 오류는 $`\mathrm{stackUnderflow}(n)` 또는 $`\mathrm{eval}(d)`다. 앞의 $`n`은 명령에 필요한 피연산자의 수이고, 뒤의 $`d`는 정의 2.2의 오류를 그대로 담는다. 한 걸음은 표와 같다.

:::table +header
*
  * 명령
  * 스택과 전제
  * 결과
*
  * `load x`
  * $`s`
  * $`\mathrm{ok}(ρ(x)::s)`
*
  * `push m`
  * $`s`
  * $`\mathrm{ok}(m::s)`
*
  * `transpose`
  * $`m::s`
  * $`\mathrm{ok}(τ(m)::s)`
*
  * `transpose`
  * $`[]`
  * $`\mathrm{error}(\mathrm{stackUnderflow}(1))`
*
  * `add`
  * $`b::a::s`, `addMatrices a b`가 $`\mathrm{ok}(m)`
  * $`\mathrm{ok}(m::s)`
*
  * `add`
  * $`b::a::s`, `addMatrices a b`가 $`\mathrm{error}(d)`
  * $`\mathrm{error}(\mathrm{eval}(d))`
*
  * `add`
  * $`[]` 또는 $`[m]`
  * $`\mathrm{error}(\mathrm{stackUnderflow}(2))`
:::

`add`의 행은 두 단계로 읽는다. (1) 꼭대기에서 오른쪽 값 $`b`와 왼쪽 값 $`a`를 꺼내고, (2) `addMatrices a b`로 두 모양을 비교한다. 값이 둘보다 적은 스택은 (1)에서 *스택 부족*으로 실패한다. $`\mathrm{stackUnderflow}(2)`의 2는 `add`에 필요한 피연산자의 수이지 모자란 수가 아니다. 모양 불일치는 (2)에서 실패하고, 기계는 덧셈의 오류 $`d`를 $`\mathrm{eval}(d)`로 감싼다. 여기서 `eval`은 오류 생성자의 이름일 뿐이다. 식을 다시 평가하는 일은 없다.

패턴 $`b::a::s`는 두 원소를 읽고 나머지를 $`s`라 부르므로 더 긴 스택에도 맞는다. $`[D,B,A]`에서는 $`b=D`, $`a=B`, $`s=[A]`다. 아래쪽의 $`A`와 $`B`는 더할 수 있지만 `add`는 스택을 뒤지지 않는다. $`B`와 $`D`를 꺼내 $`\mathrm{mismatch}(2×3,\,3×1)`로 실패한다.

표는 `load x`, `push B`, `add`를 빈 스택에서 두 환경으로 실행하고, `push B`가 빠진 명령열도 한 번 실행한다. 각 칸은 그 열의 명령이 끝난 뒤의 스택이다.

:::table +header
*
  * 환경과 명령열
  * `load x` 뒤
  * `push B` 뒤
  * `add`의 결과
*
  * $`ρ_A`, 명령 세 개
  * $`[A]`
  * $`[B,A]`
  * $`\mathrm{ok}([S])`
*
  * $`ρ_D`, 명령 세 개
  * $`[D]`
  * $`[B,D]`
  * $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`
*
  * $`ρ_A`, `[load x, add]`
  * $`[A]`
  * 명령 없음
  * $`\mathrm{error}(\mathrm{stackUnderflow}(2))`
:::

둘째 행에서 `add`는 행이 3개인 왼쪽 $`D`와 행이 2개인 오른쪽 $`B`를 받는다. `addMatrices D B`는 실패하고, 오류는 두 모양을 이 순서대로 담는다. 정의 2.4가 $`ρ_D`에서 $`x+⟨B⟩`에 주는 첫 오류와 같다. 셋째 행의 $`[A]`는 $`b::a::s`에 맞지 않으므로 `addMatrices`는 불리지도 않는다.

Lean에서 네 명령은 `Instr`의 생성자이고, `Stack`은 `List Matrix`의 이름이며, `VMError`의 두 생성자가 실패의 두 원인이다.

```lean (name := machine)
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

함수 `step`은 정의 6.1의 표를 한 행씩 따른다. `step ρ`는 명령 하나와 스택 하나를 차례로 받는다.

```lean (name := step)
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

`add`의 두 절은 순서가 중요하다. Lean은 위의 절부터 맞춰 보고, 원소가 둘 이상인 스택은 두 절에 모두 맞으므로 두 원소를 읽는 절이 먼저 와야 한다. 성공과 모양 실패는 그 절 하나를 함께 쓴다. `mapError VMError.eval`은 오류만 감싸고, 성공한 합은 그대로 두어 스택에 올리게 한다. `right :: left :: rest`는 스택에서 값을 꺼내는 순서이고, `addMatrices left right`는 소스가 더하는 순서다.

# 명령열의 실행
%%%
tag := "run-sequence"
%%%

명령열은 명령을 하나씩 실행한다. 남은 명령이 없으면 지금의 스택이 결과다. 그렇지 않으면 첫 명령을 실행한다. 성공하면 새 스택에서 나머지를 실행하고, 실패하면 그 오류가 명령열 전체의 결과다.

*정의 6.2 (명령열의 실행).* $`\mathrm{run}\ ρ\ p\ s`는 환경 $`ρ`에서 시작 스택 $`s`로 명령열 $`p`를 실행한 결과다. 규칙에서 $`ε`는 빈 명령열 `[]`이고, $`i::p`는 명령 $`i` 뒤에 명령열 $`p`가 오는 명령열이다.

$$`\dfrac{}{\mathrm{run}\ ρ\ ε\ s = \mathrm{ok}(s)}\;\textsf{Nil}\qquad \dfrac{\mathrm{step}\ ρ\ i\ s = \mathrm{ok}(t)}{\mathrm{run}\ ρ\ (i::p)\ s = \mathrm{run}\ ρ\ p\ t}\;\textsf{Ok}\qquad \dfrac{\mathrm{step}\ ρ\ i\ s = \mathrm{error}(d)}{\mathrm{run}\ ρ\ (i::p)\ s = \mathrm{error}(d)}\;\textsf{Err}`

표는 $`E`의 명령 다섯 개를 $`ρ_A`에서 $`[D]`로 실행한다. 한 행이 규칙 한 번이다. 그 행의 스택이 다음 행의 시작 스택이 되고, 이미 실행한 명령은 더 적지 않는다.

:::table +header
*
  * 남은 명령
  * 지금의 스택
  * 적용한 규칙과 다음 스택
*
  * `[load x, push B, add, transpose, transpose]`
  * $`[D]`
  * $`\textsf{Ok}`, $`[A,D]`
*
  * `[push B, add, transpose, transpose]`
  * $`[A,D]`
  * $`\textsf{Ok}`, $`[B,A,D]`
*
  * `[add, transpose, transpose]`
  * $`[B,A,D]`
  * $`\textsf{Ok}`, $`[S,D]`
*
  * `[transpose, transpose]`
  * $`[S,D]`
  * $`\textsf{Ok}`, $`[τ(S),D]`
*
  * `[transpose]`
  * $`[τ(S),D]`
  * $`\textsf{Ok}`, $`[S,D]`
*
  * `[]`
  * $`[S,D]`
  * $`\textsf{Nil}`, $`\mathrm{ok}([S,D])`를 돌려준다
:::

스택은 맨 위 행부터 아래로 계산하지만, 결과는 마지막 행에서 정해진다. *Nil*이 빈 명령열에 $`\mathrm{ok}([S,D])`를 돌려주고, 그 위의 *Ok*는 저마다 자기 실행의 결과가 바로 아래 행의 결과와 같다고 말한다. $`ρ_D`에서 같은 코드를 빈 스택으로 실행하면 *Ok* 두 번으로 $`[B,D]`에 이른 뒤 `add`가 실패한다. *Err*가 $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`를 돌려주고, 두 전치는 실행되지 않는다.

*Ok*를 쓸 때마다 명령열이 짧아지고, *Nil*과 *Err*에서는 실행이 멈춘다. 또 정의 6.1은 명령과 스택마다 결과를 정확히 하나 준다. 그래서 `run`은 관계가 아니라 목록에 대한 재귀 함수로 정의할 수 있다. `do` 블록의 `let next ← step ρ instr stack`은 *Ok*의 $`t`를 묶고, 오류는 §2.4의 평가기에서처럼 곧바로 돌려준다.

```lean (name := run)
def run (ρ : Env) : List Instr → Stack → Except VMError Stack
  | [], stack => .ok stack
  | instr :: code, stack => do
    let next ← step ρ instr stack
    run ρ code next
```

Lean에서 최적화한 식의 코드는 `foldedCode`이고, $`E`의 코드는 `originalCode`다. `shortCode`는 `push B`를 뺀 것이다. `++`는 0장에서처럼 두 목록을 이어 붙인다.

```lean (name := codes)
def foldedCode : List Instr := [.load "x", .push B, .add]
def originalCode : List Instr := foldedCode ++ [.transpose, .transpose]
def shortCode : List Instr := [.load "x", .add]
```

```lean
def S : Matrix := ⟨2, 3, fun i j => A.entry i j + B.entry i j⟩

#guard view S == ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard view (transpose S) == ((3, 2), [[-1, 2], [0, 3], [1, 4]])
#guard observe ρA bigE == .ok (view S)
#guard observe ρA sumExpr == .ok (view S)
#guard observe ρD bigE == .error (.shapeMismatch (3, 1) (2, 3))
#guard observe ρD sumExpr == .error (.shapeMismatch (3, 1) (2, 3))
```

§6.2 표의 앞 두 행은 모든 시작 스택에서 성립하고, Lean은 이를 임의의 스택 `rest`에서 확인한다. 셋째 행에는 빈 스택이 필요하다. $`[B]`에서는 같은 코드가 $`A`와 $`B`를 더해 성공한다. `rfl`은 손으로 한 것처럼 `run`과 `step`을 펼쳐 양쪽이 같은 항이 될 때까지 계산한다.

```lean (name := folded_runs)
example (rest : Stack) : run ρA foldedCode rest = .ok (S :: rest) := rfl

example (rest : Stack) :
    run ρD foldedCode rest = .error (.eval (.shapeMismatch (3, 1) (2, 3))) := rfl

example : run ρA shortCode [] = .error (.stackUnderflow 2) := rfl
```

`Matrix`는 원소를 함수로 담으므로 Lean은 행렬을 출력하거나 `==`로 비교하지 못한다. `observe`가 식에 대해 하는 것처럼, `observeStack`은 성공한 스택의 행렬을 하나씩 모양과 행으로 보이고 오류는 그대로 둔다. 7장은 실행 결과를 이 형태로 비교한다.

```lean
inductive Observation where
  | ok (stack : List ((Nat × Nat) × List (List Int)))
  | error (reason : VMError)
  deriving Repr, DecidableEq

def observeStack : Except VMError Stack → Observation
  | .ok stack => .ok (stack.map view)
  | .error err => .error err
```

```lean
#guard observeStack (run ρA [.add] [D, B, A]) ==
  .error (.eval (.shapeMismatch (2, 3) (3, 1)))
#guard observeStack (run ρA foldedCode [D]) == .ok [view S, view D]
#guard observeStack (run ρA shortCode [B]) == .ok [view S]
```

# 이어 붙인 실행
%%%
tag := "run-append"
%%%

최적화한 코드 뒤에 `transpose` 하나를 붙여 $`ρ_A`에서 $`[D]`로 실행하자. 앞의 세 명령이 $`[S,D]`를 남긴다는 것은 이미 아므로, $`[S,D]`에서 `transpose`만 실행하면 충분해야 한다. $`ρ_D`에서는 앞의 세 명령이 실패하고, 뒤에 붙인 명령이 그 오류를 바꾸면 안 된다. 정리 6.3은 모든 명령열을 어디서 자르든 이 두 사실을 준다.

진술에는 연산 둘이 나온다. 목록에서는 $`[]++q=q`이고 $`(i::p)++q=i::(p++q)`다(0장). 결과에서는 $`\mathrm{ok}(t) >>= f`가 $`f(t)`이고 $`\mathrm{error}(d) >>= f`가 $`\mathrm{error}(d)`다. 성공은 넘기고 오류는 그대로 돌려준다. Lean은 `Except`에 `>>=`를 제공하고, `do` 블록도 이것으로 쓰인다.

:::annotatedFormula
$`\forall s,\quad \mathrm{run}\ \rho\ (p \mathbin{+\!+} q)\ s \;=\; \bigl(\mathrm{run}\ \rho\ p\ s \;\gg\!=\; \mathrm{run}\ \rho\ q\bigr)`

*앞부분 실행 (`run ρ p s`)*: 시작 스택 $`s`에서 앞부분 명령열 $`p`를 먼저 실행해 `.error err` 오류로 멈추거나 갱신된 스택 `.ok t`를 남긴다.

*모나드 이음매 (`>>=`)*: $`p`가 실패하면 뒷부분 $`q`를 실행하지 않고 오류를 그대로 돌려주며(`run_append_error`), $`p`가 `.ok t`로 성공하면 `t`를 새로운 시작 스택으로 삼아 `run ρ q`에 넘긴다.
:::

*증명 전략.* 환경 `ρ`와 뒷부분 `q`를 고정하고 앞부분 목록 `p`에 대해 귀납하되, *시작 스택 `s`를 반드시 일반화*한다(`induction first generalizing stack with`). `s`의 일반화가 필수적인 이유는 `cons instr code` 단계에서 첫 명령 `instr`을 실행하는 순간 스택이 `stack`에서 `next`(예: `ρ x :: stack`)로 바뀌기 때문이다. 꼬리 명령열 `code`에는 원래 `stack`이 아니라 바뀐 `next`에 대한 귀납가정을 대입해야 한다!

*정리 6.3 (순차 실행).* 모든 환경 $`ρ`, 명령열 $`p,q`, 시작 스택 $`s`에 대해 다음이 성립한다.

$$`\mathrm{run}\ ρ\ (p++q)\ s = (\mathrm{run}\ ρ\ p\ s >>= \mathrm{run}\ ρ\ q)`

왼쪽은 명령을 이어 붙여 한 번에 실행한다. 오른쪽은 *앞부분* $`p`를 실행하고, 성공했을 때만 $`p`가 남긴 스택에서 *뒷부분* $`q`를 실행한다. 뒷부분은 앞부분 다음에 오는 후속 코드다. $`ρ`와 $`q`를 고정하고 $`p`에 대한 귀납(§2.5, 여기서는 목록에 대한 귀납)을 쓰되, 귀납가정은 모든 시작 스택에서 성립하게 둔다.

_증명._ _경우 $`p=[]`._ 왼쪽은 $`\mathrm{run}\ ρ\ q\ s`다. 오른쪽에서는 *Nil*에 의해 $`\mathrm{run}\ ρ\ []\ s=\mathrm{ok}(s)`이고, `>>=`가 $`s`를 $`q`의 실행에 넘긴다.

_경우 $`p=i::p'`._ $`(i::p')++q=i::(p'++q)`이므로 양쪽 모두 먼저 $`s`에서 $`i`를 실행한다. $`\mathrm{step}\ ρ\ i\ s=\mathrm{error}(d)`이면 양쪽 모두 $`\mathrm{error}(d)`다. 왼쪽은 *Err*에 의해, 오른쪽은 *Err*와 그 오류를 돌려주는 `>>=`에 의해 그렇다. $`\mathrm{step}\ ρ\ i\ s=\mathrm{ok}(t)`이면 *Ok*가 양쪽의 나머지를 $`t`에서 실행하므로, 양쪽은 다음 등식의 두 변이 된다.

$$`\mathrm{run}\ ρ\ (p'++q)\ t = (\mathrm{run}\ ρ\ p'\ t >>= \mathrm{run}\ ρ\ q)`

이것은 스택 $`t`에서 쓴 $`p'`의 귀납가정이다. □

귀납가정은 $`s`가 아니라 $`t`에서 쓰인다. `load x` 뒤의 $`t=ρ(x)::s`는 $`s`보다 길고, `transpose` 뒤에는 꼭대기가 바뀐다. 스택 $`s` 하나에 대해서만 진술한 가정은 $`t`에 대해 아무것도 말하지 않는다. 그래서 진술은 모든 시작 스택에 대해 성립해야 하고, 귀납도 그 일반성을 지켜야 한다(§6.5).

*따름정리 6.4 (오류 뒤의 명령은 실행되지 않는다).* $`\mathrm{run}\ ρ\ p\ s=\mathrm{error}(d)`이면 모든 $`q`에 대해 $`\mathrm{run}\ ρ\ (p++q)\ s=\mathrm{error}(d)`다.

_증명._ 정리 6.3에 의해 왼쪽은 $`\mathrm{error}(d) >>= \mathrm{run}\ ρ\ q`이고, 이것은 $`\mathrm{error}(d)`다. □

*Err*는 첫 명령이 실패하면 실행을 멈춘다. 따름정리는 앞부분 안의 어디에서 실패하든 같다고 말한다. $`ρ_D`에서 최적화한 코드가 실패하므로, 그 뒤에 전치 둘을 붙인 $`E`의 코드도 같은 오류로 실패한다.

# Lean에서 시작 스택을 일반화하기
%%%
tag := "generalize-stack"
%%%

Lean 진술에서 시작 스택은 변수 `stack`이다. `induction first`만 쓰면 이 변수가 고정되고, 가정 `ih`는 그 스택 하나에 대해서만 말한다. `induction first generalizing stack`은 `ih`를 모든 스택에 대한 진술로 만든다. 환경 `ρ`와 뒷부분 `second`는 고정해 둔다. 한 걸음은 둘 중 어느 것도 바꾸지 않기 때문이다.

경우 `cons instr code ih`에서 `simp only [List.cons_append, run]`은 이어 붙인 목록의 첫 명령을 앞으로 꺼내고 양쪽의 `run`을 한 번 펼친다. 그러면 양쪽에 모두 `step ρ instr stack`이 나타난다. `cases step ρ instr stack with`는 `instr`가 어떤 명령인지 묻지 않고 그 결과로 경우를 나눈다. 표는 전술마다 그 뒤의 목표를 보인다. 목표는 한 줄로 적고 `do` 블록의 줄 사이에는 `;`를 넣었으며, `ih`는 내내 같다.

:::table +header
*
  * 전술
  * 그 뒤의 목표
*
  * (경우의 시작)
  * `⊢ run ρ (instr :: code ++ second) stack = run ρ (instr :: code) stack >>= run ρ second`
*
  * `simp only [List.cons_append, run]`
  * `⊢ (do let next ← step ρ instr stack; run ρ (code ++ second) next) = (do let next ← step ρ instr stack; run ρ code next) >>= run ρ second`
*
  * `cases step ρ instr stack with`, 가지 `error reason`
  * `step ρ instr stack` 자리에 `Except.error reason`이 들어간 같은 목표다. 양쪽이 `Except.error reason`으로 계산되므로 `rfl`이 닫는다.
*
  * `cases step ρ instr stack with`, 가지 `ok next`
  * `Except.ok next`가 들어간 같은 목표다. 계산하면 `run ρ (code ++ second) next = run ρ code next >>= run ρ second`이고, 이것이 `ih next`다.
:::

```lean (name := run_append)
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

각 줄은 종이 증명과 맞물린다. `nil => rfl`은 경우 $`p=[]`이고, `error reason => rfl`은 첫 명령이 실패하는 경우다. `ok next => exact ih next`는 새 스택 $`t`, 여기서는 `next`에서 귀납가정을 쓴다.

`generalizing stack` 없이도 실패하는 경우는 여전히 `rfl`이다. 그러나 성공하는 경우에 `ih`는 `stack`에 대해 말하고 목표는 `next`에 대해 묻는다. 아래 조각은 `exact ih`가 목표를 닫지 못함을 `fail_if_success`로 기록한다. 그다음 완성한 정리로 목표를 닫아 파일 전체를 검사할 수 있게 한다.

```lean (name := fixed_stack_pitfall)
example (ρ : Env) (first second : List Instr) (stack : Stack) :
    run ρ (first ++ second) stack =
      (run ρ first stack >>= run ρ second) := by
  induction first with
  | nil => rfl
  | cons instr code ih =>
    simp only [List.cons_append, run]
    cases step ρ instr stack with
    | error reason => rfl
    | ok next =>
      fail_if_success exact ih
      exact run_append ρ code second next
```

구체적인 두 *명령* 앞부분 하나를 직접 따라가 보면 `fixed_stack_pitfall`이 왜 막히는지 한눈에 드러난다. $`ρ_A`에서 `first = [.load "x", .push B]`, `second = [.add]`, 시작 *스택* `stack = [D]`를 잡자. 첫 *명령* `.load "x"`가 성공하면 `step ρA (.load "x") [D]`가 `.ok [A, D]`를 돌려주므로, 남은 꼬리 `[.push B]`는 원래 `[D]`가 아니라 `next = [A, D]`에서 출발한다. 바로 이 지점에서 강화하지 않은 *귀납가정*과 일반화로 강화한 *귀납가정*이 주는 명제를 대조해 보자.

:::table +header
*
  * 증명 선택
  * 꼬리 `[.push B]`에 대해 주어진 가정 `ih`
  * `next = [A, D]` 목표와 맞물리는가?
*
  * `stack = [D]` 고정 (`induction first with`)
  * `run ρA ([.push B] ++ [.add]) [D] = run ρA [.push B] [D] >>= run ρA [.add]`
  * 아니오 — `[D]`에 묶여 있어서 `.load "x"`가 바꾼 스택 `[A, D]`에 적용할 수 없음
*
  * `stack` 일반화 (`induction first generalizing stack with`)
  * `∀ s', run ρA ([.push B] ++ [.add]) s' = run ρA [.push B] s' >>= run ρA [.add]`
  * 예 — `s' := [A, D]`를 대입한 `ih [A, D]`가 목표를 즉시 닫음
:::

따름정리 6.4는 `run_append_error`다. 정리 6.3과 실패하는 앞부분 `h`로 고쳐 쓰고, `rfl`이 오류에 대한 `>>=`를 계산한다. 7장은 두 정리를 모두 쓴다.

```lean (name := run_append_error)
theorem run_append_error (ρ : Env) (first second : List Instr)
    (stack : Stack) (err : VMError) (h : run ρ first stack = .error err) :
    run ρ (first ++ second) stack = .error err := by
  rw [run_append, h]
  rfl
```

이제 $`E`의 코드다. $`ρ_A`에서는 최적화한 코드 뒤에서 자르고, 앞부분을 이미 아는 결과로 바꾼 뒤 두 전치를 계산한다. `change`가 남은 목표, 즉 꼭대기의 $`τ(τ(S))`와 $`S`의 비교를 보이고 정리 1.5가 닫는다. $`ρ_D`에서는 앞부분이 실패하므로 따름정리 6.4가 바로 끝낸다.

```lean (name := original_runs)
example (rest : Stack) : run ρA originalCode rest = .ok (S :: rest) := by
  have h : run ρA foldedCode rest = .ok (S :: rest) := rfl
  rw [originalCode, run_append, h]
  change Except.ok (transpose (transpose S) :: rest) = .ok (S :: rest)
  rw [transpose_twice]

example (rest : Stack) :
    run ρD originalCode rest = .error (.eval (.shapeMismatch (3, 1) (2, 3))) :=
  run_append_error ρD foldedCode [.transpose, .transpose] rest _ rfl
```

그래서 손으로 쓴 두 코드는 성공하면 같은 값을, 실패하면 같은 오류를 남긴다. 정리 5.3이 $`E`와 $`x+⟨B⟩`에 대해 말한 그대로다. 이 코드들은 사람이 식 하나를 보고 고른 것이다. 7장은 모든 식의 코드를 쓰는 함수를 정의하고, 그 모든 코드에 대해 같은 사실을 증명한다.

# 더 나아가기
%%%
tag := "ch06-going-further"
%%%

본문은 따름정리 6.4에서 끝난다. 이 절은 손 번역이 하지 못하는 일을 보이고, 피연산자 순서가 뒤바뀐 기계가 어떻게 드러나는지 보이고, 성공한 실행이 스택의 깊이를 어떻게 바꾸는지 센다.

## 손 번역의 한계
%%%
tag := "translation-by-hand"
%%%

$`x+T(T(⟨B⟩))`를 손으로 옮기면 $`A`를 올리고, $`B`를 올리고, $`B`를 두 번 전치한 뒤 더한다. 두 전치는 꼭대기만 바꾸므로 $`A`는 그 아래에서 기다린다. 일반적으로 오른쪽 피연산자의 코드는 왼쪽 값이 이미 들어 있는 스택에서 시작한다. 그러므로 부분식의 코드에 대한 정리는 모든 시작 스택에서 성립해야 한다. 빈 스택이나 깊이가 정해진 스택에 대한 진술은 그 자리에 쓸 수 없다.

최적화한 코드 뒤에 같은 `[add]`를 붙이면 다른 쪽이 보인다. 정리 6.3 덕분에 앞의 세 명령의 결과에 이름을 붙이고, 뒤에 붙인 `add`를 따로 볼 수 있다.

:::table +header
*
  * 환경과 시작 스택
  * 앞의 세 명령의 결과
  * 뒤에 붙인 `add` 뒤
*
  * $`ρ_A`, $`[]`
  * $`\mathrm{ok}([S])`
  * $`\mathrm{error}(\mathrm{stackUnderflow}(2))`
*
  * $`ρ_D`, $`[]`
  * $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`
  * 앞의 세 명령의 오류를 그대로 돌려준다
*
  * $`ρ_A`, $`[D]`
  * $`\mathrm{ok}([S,D])`
  * $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`
*
  * $`ρ_A`, $`[B]`
  * $`\mathrm{ok}([S,B])`
  * $`\mathrm{ok}([B+S])`
:::

첫 행에서 뒤에 붙인 `add`는 $`S` 하나만 찾는다. 둘째 행에서는 앞의 덧셈이 실패하고 그 뒤는 아무것도 실행되지 않는다. 셋째 행의 오류는 둘째 행과 같지만, 왼쪽 $`D`와 오른쪽 $`S`를 더하는 뒤에 붙인 `add`에서 나온다. 결과는 어느 명령이 실패했는지 기록하지 않는다. 넷째 행에서는 시작 스택의 $`B`가 피연산자가 되고, 합의 행은 $`[0, 1, 2], [3, 4, 5]`다. 앞부분 뒤의 코드는 앞부분이 남긴 스택에서 시작하고, 그 스택에서 무엇을 가져갈지는 그 코드가 정한다.

```lean
#guard observeStack (run ρA (foldedCode ++ [.add]) []) == .error (.stackUnderflow 2)
#guard observeStack (run ρD (foldedCode ++ [.add]) []) ==
  .error (.eval (.shapeMismatch (3, 1) (2, 3)))
#guard observeStack (run ρA (foldedCode ++ [.add]) [D]) ==
  .error (.eval (.shapeMismatch (3, 1) (2, 3)))
#guard observeStack (run ρA (foldedCode ++ [.add]) [B]) ==
  .ok [((2, 3), [[0, 1, 2], [3, 4, 5]])]
#guard observeStack (run ρA [.load "x", .push B, .transpose, .transpose, .add] []) ==
  .ok [view S]
```

## 피연산자 순서가 뒤바뀐 기계
%%%
tag := "operand-order"
%%%

기계가 피연산자를 거꾸로 받는다고 하자. 성공하는 실행 하나로는 드러나지 않는다. 코드 `[push B, load x, add]`는 $`ρ_A`에서 $`B+A`를 계산하는데, 원소별 덧셈은 교환법칙이 성립하므로 합은 여전히 $`S`다. $`ρ_D`에서는 같은 코드가 $`B`와 $`D`를 더하다가 반대 순서의 모양 $`\mathrm{mismatch}(2×3,\,3×1)`로 실패한다. 두 순서는 실패하는 실행에서만 갈린다. §6.1이 피연산자의 순서를 오류의 순서로 정한 이유다.

```lean (name := reversedRuns)
def reversedCode : List Instr := [.push B, .load "x", .add]

#eval observeStack (run ρA reversedCode [])
#eval observeStack (run ρD reversedCode [])
```

```leanOutput reversedRuns
Chapter06.Observation.ok [((2, 3), [[-1, 0, 1], [2, 3, 4]])]
```

```leanOutput reversedRuns
Chapter06.Observation.error (Chapter06.VMError.eval (Chapter02.EvalError.shapeMismatch (2, 3) (3, 1)))
```

## 스택의 깊이
%%%
tag := "stack-depth"
%%%

성공한 명령은 스택에 놓인 값의 수를 정해진 만큼 바꾼다. `load`와 `push`는 하나를 더하고, `transpose`는 수를 그대로 두고, `add`는 둘을 내리고 하나를 올린다. 명령열에 대해 이 양을 모두 더한 것이 그 명령열의 순변화다.

```lean (name := effect)
def effect : Instr → Int
  | .load _ | .push _ => 1
  | .transpose => 0
  | .add => -1

def netEffect : List Instr → Int
  | [] => 0
  | i :: code => effect i + netEffect code

example : netEffect foldedCode = 1 := rfl
example : netEffect originalCode = 1 := rfl
example : netEffect shortCode = 0 := rfl
```

$`\mathrm{run}\ ρ\ p\ s=\mathrm{ok}(t)`이면 $`t`의 길이는 $`s`의 길이에 $`p`의 순변화를 더한 것이다. 최적화한 코드와 $`E`의 코드는 순변화가 모두 1이고, 실제로 시작 스택 위에 값 하나를 남긴다. 역은 성립하지 않는다. `shortCode`의 순변화는 0이지만, 값이 둘 생기기 전에 `add`가 와서 빈 스택에서 실패한다. 과제 [C06-DEPTH](chapter-06/index.html#C06-DEPTH)는 이 등식을 `omega`로 증명한다. 7장은 모든 식의 생성 코드가 성공하면 값을 정확히 하나 남긴다는 것을 보인다.

# 요약
%%%
tag := "ch06-summary"
number := false
%%%

이 장의 번호 붙은 정의와 정리:

:::table +header
*
  * 번호
  * 진술
  * Lean 이름
*
  * 정의 6.1
  * 네 명령, 스택, 기계 오류, 그리고 한 걸음의 결과.
  * `Instr`, `Stack`, `VMError`, `step`
*
  * 정의 6.2
  * 실행은 명령을 앞에서부터 실행하고 첫 오류에서 멈춘다.
  * `run`
*
  * 정리 6.3
  * 모든 시작 스택 $`s`에서 $`\mathrm{run}\ ρ\ (p++q)\ s = (\mathrm{run}\ ρ\ p\ s >>= \mathrm{run}\ ρ\ q)`.
  * `run_append`
*
  * 따름정리 6.4
  * $`p`가 $`\mathrm{error}(d)`로 실패하면 $`p++q`도 같은 $`\mathrm{error}(d)`로 실패한다.
  * `run_append_error`
:::

이 장의 Lean 구성 요소, 절 순서대로. 마지막 칸은 이 장에서 새로 나왔는지, 앞 장의 것을 새로 응용했는지를 적는다.

:::table +header
*
  * 구성 요소
  * 하는 일
  * 구분
*
  * 명령과 스택에 쓰는 `List`, `[]`, `::`, `++`
  * 명령열과 스택은 목록이고, 첫 원소부터 읽는다.
  * 0장, §6.2와 §6.3에서 응용
*
  * `Except.mapError`
  * 결과의 오류만 바꾸고 성공은 그대로 둔다.
  * 새로 나옴
*
  * `Except`의 `>>=`
  * 성공은 함수에 넘기고 오류는 그대로 돌려준다. `do` 블록도 이것으로 쓰인다.
  * 새로 나옴
*
  * `induction first generalizing stack with`
  * 목록에 대한 구조적 귀납. 귀납가정이 `stack`의 모든 값에 대해 성립한다.
  * 귀납은 2장. `generalizing`은 본문에서는 새로 나옴. 먼저 쓴 곳은 과제 C03-DET
*
  * `List.cons_append`
  * `(a :: as) ++ bs = a :: (as ++ bs)`. 이어 붙인 목록의 첫 명령을 앞으로 꺼낸다.
  * 새로 나옴
*
  * `cases step ρ instr stack with`
  * 계산한 결과로 경우를 나누고 목표의 그 자리를 모두 바꾼다.
  * 4장, §6.5에서 응용
*
  * `fail_if_success tac`
  * `tac`이 실패할 때만 성공한다. 적용되지 않는 전술을 기록한다.
  * 5장, §6.5에서 응용
*
  * 정수로 본 길이에 쓰는 `omega`
  * 길이와 순변화 사이의 선형 등식을 닫는다.
  * 0장, 과제 C06-DEPTH(§6.6.3)에서 응용
:::

이 장의 실습 문제는 [연습](chapter-06/index.html#ch06-exercises)과 [과제](chapter-06/index.html#ch06-homework) 절에 있다.

::::proofExercise "칠판 종합 연습 — 왜 step은 꼭대기를 오른쪽 피연산자로 삼는 b :: a :: rest로 패턴 매칭하는가"
환경 `ρ_D`(`x ↦ D` 모양 $`3\times 1`, `B` 모양 $`2\times 3`, `A` 모양 $`2\times 3`)에서 시작 스택 `[A]` 위에 `p = [.load "x", .push B, .add]`를 실행해 보자. `.add` 실행 직전의 스택과 `.add`의 반환값을 적고, 만약 `step`이 `b :: a :: rest` 대신 `a :: b :: rest`로 패턴 매칭했다면 `.add`가 어떤 잘못된 오류를 보고할지 설명하라.

1. 시작 스택 `[A]`에서 `.load "x"`가 `D`를 올려 `[D, A]`가 되고, 이어서 `.push B`가 꼭대기에 `B`를 올려 `.add` 직전 스택은 `[B, D, A]`가 된다.
2. `step`은 `b :: a :: rest` 패턴 매칭으로 꼭대기 `b = B`를 오른쪽 피연산자, 그 아래 `a = D`를 왼쪽 피연산자, `rest = [A]`를 바닥 스택으로 읽으므로 `addMatrices D B`를 호출해 `.error (.eval (.shapeMismatch (3, 1) (2, 3)))`을 내며, 이는 소스 `eval ρD (x + ⟨B⟩)`와 일치한다!
3. 만약 `step`이 `a :: b :: rest`로 읽었다면 `addMatrices B D`를 호출해 `.shapeMismatch (2, 3) (3, 1)` 오류를 냈을 것이다. 성공하는 덧셈 `A + B = B + A`에서는 이 버그가 숨겨지지만 모양 불일치에서 즉시 들통난다!
::::

# 더 읽을거리
%%%
tag := "ch06-further"
number := false
%%%

* Xavier Leroy, [_The Formal Verification of Compilers_](https://xavierleroy.org/courses/DSSS-2017/slides.pdf), 강의 슬라이드, DeepSpec Summer School, 2017, 슬라이드 19–23 「The IMP virtual machine」. 명령 목록, 프로그램 카운터, 저장소, 중간 결과를 담는 정수 스택으로 이루어진 기계를 다룬다.
* Tobias Nipkow, Gerwin Klein, [_Concrete Semantics with Isabelle/HOL_](https://concrete-semantics.org/), Springer, 2014, §3.3 「Stack Machine and Compilation」. 명령 목록에 대한 재귀로 정의한 스택 기계와, 이어 붙인 목록에 대한 같은 보조정리를 다룬다.
* Anne Baanen, Alexander Bentkamp, Jasmin Blanchette, Xavier Généreux, Johannes Hölzl, Jannis Limperg, [_The Hitchhiker's Guide to Logical Verification_](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf), 2026 데스크톱판, §5.7 「Lists」, §7.2 「Two Operations and Three Laws」. `generalizing`을 쓴 목록 귀납과 연산 `>>=`를 다룬다.

# 연습
%%%
tag := "ch06-exercises"
number := false
%%%

본문의 정의를 바로 써 보는 기계의 손 실행과 짧은 Lean 증명이다. 풀기 전에 종이에 먼저 적어 보자. 시작 파일을 복사하고 검사기를 실행하는 방법은 [1장 연습](chapter-01/index.html#ch01-exercises) 머리의 안내와 같다.

## C06-OPERANDS · `add` 직전에 무엇이 있는가? ★
%%%
tag := "C06-OPERANDS"
%%%

세 실행에서 `add` 직전의 스택을 종이에 적는다. 스택은 꼭대기부터 적는다.

* (1a) 빈 스택에서 `[load x, add]`를 실행한다. `x = A`이면 값 하나가 올라간다.
* (1b) `x = D`일 때, 최적화한 코드의 `add` 직전 스택에는 어떤 두 값이 있는가?
* (1c) 같은 최적화한 코드를 `x = A`로 실행한다. `add` 직전의 두 값과 실행 뒤의 꼭대기를 적는다.

오류마다 필요했던 원소의 수나 비교한 두 모양을 순서대로 적는다. Lean에서는 세 실행의 결과를 말하는 정리 `operands_short`, `operands_mismatch`, `operands_sum`을 증명한다.

```
cp -n exercises/06/C06-OPERANDS.lean MyC06Operands.lean
python3 check_exercise.py C06-OPERANDS MyC06Operands.lean
```

힌트: $`[A]`는 $`b::a::s` 꼴인가? 아니라면 정의 6.1의 어느 행이 적용되는가? 값이 둘이면 아래쪽 값이 `addMatrices`의 첫 인자이고, 세 등식은 모두 `rfl`이 확인한다.

[풀이 ↓](chapter-06/index.html#sol-C06-OPERANDS)

## C06-PREPARE · 준비 코드와 그 뒤의 명령 ★
%%%
tag := "C06-PREPARE"
%%%

`prepare`는 최적화한 코드의 앞 두 명령이다. 시작 스택 `[D]`에서 준비가 끝나면 무엇이 남는가? 그 스택에서 합을 계산하고 전치하도록 `combine`을 이어 붙인다. 처음부터 있던 `D`가 어디에 남는지도 확인한다.

Lean에서는 `prepare_on_D`를 먼저 증명한다. `prepare_then_combine`에서는 준비 뒤의 스택을 다시 계산하지 않고, 정리 6.3으로 실행을 둘로 나눈 뒤 방금 증명한 결과를 쓴다.

```
cp -n exercises/06/C06-PREPARE.lean MyC06Prepare.lean
python3 check_exercise.py C06-PREPARE MyC06Prepare.lean
```

힌트: `rw [run_append]`는 `run ρA (prepare ++ combine) [D]`를 `run ρA prepare [D] >>= run ρA combine`으로 바꾼다. 그다음 어떤 등식이 앞부분을 바꿀 수 있는가?

[풀이 ↓](chapter-06/index.html#sol-C06-PREPARE)

## C06-FAILURE · 같은 후속 코드, 두 실패 위치 ★
%%%
tag := "C06-FAILURE"
%%%

최적화한 코드 뒤에 `[add]`를 붙여 빈 스택에서 실행한다. 두 환경 중 어디에서 첫 `add`가 실패하는가? 다른 환경에 대해서는 첫 `add`까지 성공한 스택을 적고, 다음 `add`가 낼 오류를 예측한다.

Lean에서는 정리 6.3이나 따름정리 6.4로 두 등식 `failure_on_A`와 `failure_on_D`를 증명한다.

```
cp -n exercises/06/C06-FAILURE.lean MyC06Failure.lean
python3 check_exercise.py C06-FAILURE MyC06Failure.lean
```

힌트: 앞부분이 성공하는 쪽은 `run_append`로 나누고, 앞부분의 결과를 `have`로 적어 고쳐 쓴다. 실패하는 쪽은 `rfl`로 증명한 앞부분의 오류 등식을 `run_append_error`에 넘긴다.

[풀이 ↓](chapter-06/index.html#sol-C06-FAILURE)

# 과제
%%%
tag := "ch06-homework"
number := false
%%%

C06-SCALE, C06-APPEND, C06-POSITION 세 과제는 기계를 넓히고, C06-DEPTH 과제는 본문 기계의 성질을 증명한다. 시작 파일을 복사하고 검사하는 방법은 연습과 같다.

정수 `a`를 담은 명령 `scale a`를 기계에 더한다. 1장 과제에서처럼 스칼라곱은 행과 열의 수를 지키고 좌표마다 값에 `a`를 곱한다. 여기서는 기계만 넓히고, 앞 장의 식이나 평가 규칙은 넓히지 않는다.

C06-SCALE, C06-APPEND, C06-POSITION 세 과제가 함께 쓰는 확장 기계는 아래와 같다. `ScaleInstr`에서 `base i`는 본문의 명령 `i`를 감싸고, `stepScale`은 그것을 본문의 `step`으로 실행한다. `scale a`는 꼭대기의 행렬 하나에 `a`를 곱한다. `runScale`은 정의 6.2에서 한 걸음 함수만 `stepScale`로 바꾼 것이다. 7장 과제는 이 정의들을 그대로 쓴다.

```lean
inductive ScaleInstr where
  | base (instr : Instr)
  | scale (factor : Int)

def stepScale (ρ : Env) : ScaleInstr → Stack → Except VMError Stack
  | .base instr, stack => step ρ instr stack
  | .scale a, m :: rest => .ok (scaleMatrix a m :: rest)
  | .scale _, [] => .error (.stackUnderflow 1)

def runScale (ρ : Env) : List ScaleInstr → Stack → Except VMError Stack
  | [], stack => .ok stack
  | instr :: code, stack => do
    let next ← stepScale ρ instr stack
    runScale ρ code next
```

## C06-SCALE · 값 하나의 스칼라곱 ★★
%%%
tag := "C06-SCALE"
%%%

먼저 빈 스택과 `m :: rest`에서 `scale a`의 종이 규칙을 각 규칙의 결과와 함께 적는다. 확장 타입에서 `base i`는 기존 명령을 본문의 `step`으로 실행한다. 배율이 0이면 각 규칙에서 무슨 일이 일어나는가? 빈 스택에서 영행렬을 만들 수 없는 이유는 무엇이고, 스택에 값이 있을 때 영행렬의 크기는 무엇이 정하는가?

Lean에서는 종이 규칙을 `stepScale`로 확인한다. `scale_empty`와 `scale_top`이 두 규칙이고, `scale_zero_empty`와 `scale_zero_top`이 배율 0인 경우다.

```
cp -n exercises/06/C06-SCALE.lean MyC06Scale.lean
python3 check_exercise.py C06-SCALE MyC06Scale.lean
```

힌트: `scaleMatrix 0 m`은 누구의 행과 열의 수를 지키는가? 빈 스택에서는 그 행렬이 어디서 올 수 있는가?

[풀이 ↓](chapter-06/index.html#sol-C06-SCALE)

## C06-APPEND · 정리 6.3 다시 증명하기 ★★★
%%%
tag := "C06-APPEND"
%%%

`runScale`에 대해 정리 6.3과 같은 등식을 증명한다. 귀납 단계에서 `stepScale`을 펼쳐 명령을 하나씩 다루지 않는다. 대신 어느 식의 두 결과만 보면 되는지 밝힌다. 두 경우마다, 새 명령을 빈 스택과 비어 있지 않은 스택에서 어떻게 다루는지 한 문장씩 적는다.

Lean에서는 `runScale_append`를 증명한다.

```
cp -n exercises/06/C06-APPEND.lean MyC06Append.lean
python3 check_exercise.py C06-APPEND MyC06Append.lean
```

힌트: §6.5의 `run_append` 증명에서 `run`과 `step`을 각각 무엇으로 바꾸면 되는가? 귀납가정을 모든 시작 스택에서 쓰려면 무엇을 일반화해야 하는가?

[풀이 ↓](chapter-06/index.html#sol-C06-APPEND)

## C06-POSITION · 준비 명령의 자리 ★
%%%
tag := "C06-POSITION"
%%%

시작 스택이 `[]`일 때 `[load x, scale 0]`은 무엇을 남기는가? 두 명령의 순서를 바꾸면 어떻게 되는가? 바꾼 순서의 결과는 첫 걸음의 결과를 정리 6.3의 오류 가지와 이어 설명한다.

Lean에서는 두 실행 결과 `position_load_first`와 `position_scale_first`를 증명한다.

```
cp -n exercises/06/C06-POSITION.lean MyC06Position.lean
python3 check_exercise.py C06-POSITION MyC06Position.lean
```

힌트: 바꾼 순서에서 첫 명령 `scale 0`은 어떤 스택을 받는가? 그 걸음이 오류이면 `runScale`은 남은 명령을 어떻게 하는가?

[풀이 ↓](chapter-06/index.html#sol-C06-POSITION)

## C06-DEPTH · 실행 뒤 스택의 깊이 ★★
%%%
tag := "C06-DEPTH"
%%%

§6.6.3은 함수 `effect`와 `netEffect`로 성공한 실행이 스택의 깊이를 어떻게 바꾸는지 셌다. 그 셈을 Lean에서 증명한다. `add`가 깊이를 낮추므로 길이는 정수로 비교한다.

1. 명령 하나: `step ρ i s = .ok t`이면 `t`의 길이는 `s`의 길이에 `effect i`를 더한 것이다(`step_length`).
1. 명령열: `run ρ p s = .ok t`이면 `t`의 길이는 `s`의 길이에 `netEffect p`를 더한 것이다(`run_length`).
1. 종이에서: `shortCode`의 순변화는 0이다. 2번이 빈 스택에서의 실행에 대해 아무것도 말하지 않는 이유는 무엇인가?

```
cp -n exercises/06/C06-DEPTH.lean MyC06Depth.lean
python3 check_exercise.py C06-DEPTH MyC06Depth.lean
```

힌트: 1번은 `cases i`로 나눈 뒤 스택으로 나눈다. 값이 둘인 `add`에서는 `addMatrices a b`로도 나눈다. 2번은 §6.5처럼 `s`를 일반화해 `p`에 대한 귀납을 쓰고, `omega`가 `step_length`와 귀납가정을 묶게 한다.

[풀이 ↓](chapter-06/index.html#sol-C06-DEPTH)

# 풀이
%%%
tag := "ch06-solutions"
number := false
%%%

각 풀이의 Lean 블록은 시작 파일의 `sorry`를 채운 것이다. 시작 파일 머리의 `import`와 `open` 줄 뒤에 두면 검사기를 통과한다.

## C06-OPERANDS
%%%
tag := "sol-C06-OPERANDS"
%%%

`add` 직전의 스택은 $`[A]`, $`[B,D]`, $`[B,A]`다. (1a)에서 $`[A]`는 두 원소 패턴에 맞지 않으므로 결과는 `stackUnderflow 2`다. 2는 `add`가 요구하는 원소 두 개다. (1b)에서 왼쪽 값은 $`D`, 오른쪽 값은 $`B`이므로 오류는 $`\mathrm{mismatch}(3×1,\,2×3)`이다. (1c)에서 두 값은 모두 2×3이고 실행 뒤의 꼭대기는 $`S`다. 세 등식은 모두 정의를 펼치는 계산이므로 `rfl`이 닫는다.

```lean -keep
theorem operands_short : run ρA shortCode [] = .error (.stackUnderflow 2) := rfl

theorem operands_mismatch :
    run ρD foldedCode [] = .error (.eval (.shapeMismatch (3, 1) (2, 3))) := rfl

theorem operands_sum : run ρA foldedCode [] = .ok [S] := rfl
```

## C06-PREPARE
%%%
tag := "sol-C06-PREPARE"
%%%

준비가 끝나면 스택은 $`[B,A,D]`다. 합치는 두 명령은 $`[S,D]`를 거쳐 $`[τ(S),D]`에 이른다. 처음부터 있던 $`D`는 내내 맨 아래에 있다. 두 번째 증명은 `run_append`로 `prepare`와 `combine`의 경계에서 나누고, 앞부분을 `prepare_on_D`로 바꾼 뒤 남은 두 명령만 계산한다.

```lean -keep
def prepare : List Instr := [.load "x", .push B]
def combine : List Instr := [.add, .transpose]

theorem prepare_on_D : run ρA prepare [D] = .ok [B, A, D] := rfl

theorem prepare_then_combine :
    run ρA (prepare ++ combine) [D] = .ok [transpose S, D] := by
  rw [run_append, prepare_on_D]
  rfl
```

## C06-FAILURE
%%%
tag := "sol-C06-FAILURE"
%%%

$`ρ_A`에서는 첫 합이 $`[S]`를 남기고, 둘째 `add`가 스택 부족으로 실패한다. $`ρ_D`에서는 첫 `add`의 모양 오류가 최종 결과다. 둘째 `add`가 시작할 스택은 생기지 않는다. 첫 증명은 앞부분의 성공 등식 `h`로 고쳐 쓰고 남은 `add` 하나를 계산하며, 둘째 증명은 따름정리 6.4인 `run_append_error`에 앞부분의 실패 등식을 넘긴다.

```lean -keep
theorem failure_on_A :
    run ρA (foldedCode ++ [.add]) [] = .error (.stackUnderflow 2) := by
  have h : run ρA foldedCode [] = .ok [S] := rfl
  rw [run_append, h]
  rfl

theorem failure_on_D :
    run ρD (foldedCode ++ [.add]) [] =
      .error (.eval (.shapeMismatch (3, 1) (2, 3))) :=
  run_append_error ρD foldedCode [.add] [] _ rfl
```

## C06-SCALE
%%%
tag := "sol-C06-SCALE"
%%%

`m :: rest`에서의 결과는 `ok (scaleMatrix a m :: rest)`다. `[]`에서의 결과는 `error (stackUnderflow 1)`이다. 배율이 0이어도 두 규칙이 그대로 적용된다. 0을 곱할 때도 행렬 하나를 읽어 그 모양의 영행렬을 만든다. 빈 스택에는 그 모양을 줄 값이 없다. 스택에 값이 있으면 꼭대기 행렬의 모양이 영행렬의 크기를 정한다.

```lean -keep
theorem scale_empty (ρ : Env) (a : Int) :
    stepScale ρ (.scale a) [] = .error (.stackUnderflow 1) := rfl

theorem scale_top (ρ : Env) (a : Int) (m : Matrix) (rest : Stack) :
    stepScale ρ (.scale a) (m :: rest) = .ok (scaleMatrix a m :: rest) := rfl

theorem scale_zero_empty : stepScale ρA (.scale 0) [] = .error (.stackUnderflow 1) :=
  scale_empty ρA 0

theorem scale_zero_top : stepScale ρA (.scale 0) [A, D] = .ok [scaleMatrix 0 A, D] :=
  scale_top ρA 0 A [D]
```

## C06-APPEND
%%%
tag := "sol-C06-APPEND"
%%%

첫 명령이 `scale a`이고 스택이 비어 있으면 `stepScale`이 `error`를 돌려주므로 증명은 오류 가지로 간다. 스택이 `m :: rest`이면 성공 가지로 가고, `scaleMatrix a m :: rest`를 귀납가정에 넣는다. 증명은 `stepScale`의 두 결과만 보므로 본문의 정리와 같은 줄로 쓸 수 있다.

```lean -keep
theorem runScale_append (ρ : Env) (first second : List ScaleInstr) (stack : Stack) :
    runScale ρ (first ++ second) stack =
      (runScale ρ first stack >>= runScale ρ second) := by
  induction first generalizing stack with
  | nil => rfl
  | cons instr code ih =>
    simp only [List.cons_append, runScale]
    cases stepScale ρ instr stack with
    | error reason => rfl
    | ok next => exact ih next
```

## C06-POSITION
%%%
tag := "sol-C06-POSITION"
%%%

`load x`를 먼저 실행하면 `A`가 올라가고, `scale 0`은 2×3 영행렬 하나를 남긴다. 순서를 바꾸면 첫 명령이 스택 부족으로 실패하므로 실행은 `load x`에 이르지 못한다. `[scale 0, load x]`를 `[scale 0] ++ [load x]`로 나누면 앞부분이 오류이므로, 정리의 오류 가지가 그 오류를 그대로 돌려준다. 두 등식 모두 계산으로 닫힌다.

```lean -keep
theorem position_load_first :
    runScale ρA [.base (.load "x"), .scale 0] [] = .ok [scaleMatrix 0 A] := rfl

theorem position_scale_first :
    runScale ρA [.scale 0, .base (.load "x")] [] = .error (.stackUnderflow 1) := rfl
```

## C06-DEPTH
%%%
tag := "sol-C06-DEPTH"
%%%

1번에서는 정의 6.1의 성공하는 행 하나가 경우 하나다. `load`와 `push`는 원소를 하나 더하고, `transpose`는 하나를 바꾼다. 성공한 `add`는 $`b`와 $`a`를 꺼내 합 하나를 올리므로, 길이는 나머지의 길이 더하기 2에서 나머지의 길이 더하기 1이 된다. 실패하는 행은 가정 `h`와 모순이다. 2번은 정리 6.3의 증명을 따른다. 첫 명령이 실패하면 `h`와 모순이고, 성공하면 첫 걸음에는 `step_length`를, 새 스택 `u`에는 귀납가정을 쓴다.

3번: 빈 스택에서 `shortCode`는 실패하므로 그 실행은 `.ok t`가 될 수 없고, 2번은 적용되지 않는다. 순변화는 성공한 실행이 하는 일을 센다. 실행이 성공하는지는 명령마다 그 직전의 깊이에 달려 있다.

```lean -keep
theorem step_length {ρ : Env} {i : Instr} {s t : Stack} (h : step ρ i s = .ok t) :
    (t.length : Int) = s.length + effect i := by
  cases i with
  | load x => cases h; simp [effect]
  | push m => cases h; simp [effect]
  | transpose =>
    cases s with
    | nil => cases h
    | cons m rest => cases h; simp [effect]
  | add =>
    match s with
    | [] => cases h
    | [m] => cases h
    | b :: a :: rest =>
      cases hm : addMatrices a b with
      | error d => simp [step, hm, Except.mapError] at h; cases h
      | ok m =>
        simp [step, hm, Except.mapError] at h
        cases h
        simp [effect]
        omega

theorem run_length {ρ : Env} {p : List Instr} {s t : Stack} (h : run ρ p s = .ok t) :
    (t.length : Int) = s.length + netEffect p := by
  induction p generalizing s with
  | nil => cases h; simp [netEffect]
  | cons i code ih =>
    simp only [run] at h
    cases hs : step ρ i s with
    | error d => rw [hs] at h; cases h
    | ok u =>
      rw [hs] at h
      have h1 := step_length hs
      have h2 := ih h
      simp only [netEffect]
      omega
```

```lean -show
end Chapter06
```
