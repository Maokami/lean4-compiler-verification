-- English SHA-256: b127dce51a329fd03c1544c8a5cd305356cbe359f9830aab7f3eca2ed9c5860a
-- Terminology SHA-256: c2797e2aecb4a7955f73e9350697c14e935971f3ad9950f4d04ac62ab260609c
import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Translations.Ch06

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "코드 생성의 정확성" =>
%%%
tag := "ch07"
file := "chapter-07"
%%%

:::chapterGuide
*이 장에서.* 코드 생성 함수 `compile`을 정의하고 임의의 시작 스택에 대한 스택 보존을 증명한 뒤, 최적화와 순차 실행을 결합해 임의의 후속 코드에 대한 컴파일러 정확성을 증명한다.

*선수 지식.* 5장의 최적화기 건전성(`opt_equiv`)과 6장의 순차 실행 정리(`run_append`).

*이어지는 내용.* 여러 장에 걸친 스칼라곱 과제를 풀어 보거나 전체 Lean 4 모듈 소스를 열람하고 GitHub Codespaces에서 직접 확인해 볼 수 있다.
:::

*Lean 4* · [ToyJaxBook.Core.Ch07](lean/Ch07.html) (컴파일러 정확성) · [전체 Lean 소스](lean/index.html)

6장에서는 접은 식 $`x+⟨B⟩`를 사람이 손으로 명령 $`[\mathrm{load}\ x,\ \mathrm{push}\ B,\ \mathrm{add}]`로 옮기고 시작 스택 $`[D]`에서 실행했다. 세 명령이 끝나자 스택은 $`[S,D]`였고, 저장해 둔 $`D`는 한 번도 읽히지 않았다. 시작 스택이 $`[B]`일 때도 세 명령은 $`[S,B]`를 남겼고, 그 뒤에 붙인 $`\mathrm{add}`에서야 $`B`가 피연산자가 되었다. 이제 호출자가 이 세 명령을 자기 코드 한가운데에 끼운다고 하자. 호출자는 행렬 $`D`를 스택에 저장해 두었고, $`E`의 값을 받으면 그것을 전치하려 한다. 실행할 명령은 $`[\mathrm{load}\ x,\ \mathrm{push}\ B,\ \mathrm{add},\ \mathrm{transpose}]`이고 시작 스택은 $`[D]`다. $`x`에 $`A`를 넣으면 저장해 둔 $`D`는 끝까지 제자리에 남을까? $`x`에 $`D`를 넣으면 호출자의 $`\mathrm{transpose}`는 실행될까? 6장의 계산이 이 두 질문에 답할 재료를 이미 주지만, 그것은 사람이 $`E` 하나를 보고 고른 세 명령에 대한 답이다. 더 어려운 질문은 그다음이다. 명령을 사람이 손으로 쓰지 않고 함수가 식에서 만들어 낸다면, 그 함수가 어떤 식에 대해서도, 호출자가 어떤 스택을 저장해 두고 뒤에 어떤 명령을 붙이더라도 소스가 약속한 값과 첫 오류를 지킨다는 것을 어떻게 증명할까?

1·2장의 평가가 이상화된 인터프리터이고 6장의 기계가 이상화된 프로세서라면, 이 장에서 정의할 번역 $`G`는 이상화된 컴파일러다. 인터프리터는 식을 받아 곧바로 값을 계산하지만, 컴파일러는 계산을 직접 하지 않고 기계가 실행할 명령을 만든다. 그러므로 컴파일러가 옳다는 말은 “명령을 실행한 결과가 식을 평가한 결과와 맞아떨어진다”는 정리로만 설 수 있다. 이 장을 덮을 때 독자는 그 정리를 두 단계(정리 7.2, 정리 7.3)로 진술하고 경우별로 증명할 수 있어야 한다. 또 호출자가 붙인 코드가 실패했을 때, 그 실패가 소스의 오류인지 호출자 코드의 오류인지를 정리로 가려낼 수 있어야 한다. 이 장의 정리 7.3이 책 첫머리에 던진 질문에 대한 답이다.

```lean -show
namespace Chapter07

open Chapter01 (Matrix transpose)
open Chapter02 (Expr Env EvalError eval addMatrices competing SExpr seval)
open Chapter04 (A B D ρA ρD sumExpr bigE)
open Chapter05 (opt opt_equiv sopt)
open Chapter06 (Instr Stack VMError step run run_append Observation observeStack
  ScaleInstr stepScale runScale)
```

# 앞 장에서 받는 것
%%%
tag := "compiler-prerequisites"
number := false
%%%

이 장은 앞의 여섯 장이 세운 것을 거의 모두 쓴다. 행렬 값 $`m`은 행의 수, 열의 수, 각 좌표의 정수로 이루어지고, 전치 $`τ(m)`은 두 축을 맞바꾼다. 예제에 쓸 행렬은 1장의 $`A`와 $`D`, 2장에서 더한 $`B`, 그리고 합 $`S=A+B`다.

:::table +header
*
  * 이름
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
*
  * $`τ(S)`
  * 3×2
  * \[−1, 2\], \[0, 3\], \[1, 4\]
:::

환경은 4장과 같은 둘이다. $`ρ_A`는 $`x`에 $`A`를, $`ρ_D`는 $`x`에 $`D`를 주고, 두 환경 모두 $`y`에는 $`D`를 준다. 이 책의 관통 예제는 $`E=T(T(x+⟨B⟩))`다. 3장의 평가(정의 3.1)는 식 하나와 환경 하나를 받아 $`\mathrm{ok}(m)` 또는 $`\mathrm{error}(d)`를 돌려준다. 덧셈은 왼쪽부터 계산하고, 왼쪽이 실패하면 오른쪽을 보지 않으며, 두 값의 모양이 다르면 왼쪽 모양을 앞에 둔 $`\mathrm{mismatch}(p,q)`로 실패한다. $`E`는 $`ρ_A`에서 $`\mathrm{ok}(S)`를, $`ρ_D`에서 $`\mathrm{error}(\mathrm{mismatch}(3×1,\,2×3))`을 낸다.

5장에서는 최적화기 $`\mathrm{opt}`를 정의했고(정의 5.1) $`\mathrm{opt}(E)=x+⟨B⟩`를 계산했다. 정리 5.3은 모든 식 $`e`에 대해 $`\mathrm{opt}(e)≈e`, 곧 모든 환경 $`ρ`에서 $`\mathrm{eval}\ ρ\ (\mathrm{opt}(e))=\mathrm{eval}\ ρ\ e`라고 말한다. 결과가 값이면 같은 값이고, 오류이면 두 모양의 순서까지 같은 오류다.

6장은 이 식을 실행할 기계를 세웠다. 명령은 넷이다. $`\mathrm{load}\ x`는 환경에서 $`x`의 값을 읽어 스택 맨 위에 올리고, $`\mathrm{push}\ m`은 행렬 $`m`을 올린다. $`\mathrm{transpose}`는 맨 위의 값 하나를 그 전치로 바꾸며, 스택이 비어 있으면 $`\mathrm{stackUnderflow}(1)`로 실패한다. $`\mathrm{add}`는 스택이 $`b::a::s`일 때 맨 위의 $`b`를 오른쪽, 그 아래 $`a`를 왼쪽 피연산자로 꺼내 $`a+b`를 $`s` 위에 놓는다. 모양이 다르면 소스와 같은 $`\mathrm{mismatch}` 오류 $`d`를 기계 오류 $`\mathrm{eval}(d)`로 감싸 실패하고, 값이 둘보다 적으면 $`\mathrm{stackUnderflow}(2)`로 실패한다(정의 6.1). 스택은 맨 위부터 적는다. $`[S,D]`는 맨 위에 $`S`, 그 아래 $`D`가 있는 스택이다. 명령열의 실행 $`\mathrm{run}\ ρ\ p\ s`는 명령을 앞에서부터 하나씩 실행하고, 어느 명령이 실패하면 그 자리에서 그 오류로 끝난다(정의 6.2).

6장의 정리 6.3이 정리 7.2와 정리 7.3의 증명에서 쓰인다. 두 명령열을 이은 $`p++q`를 실행하는 것은 $`p`를 먼저 실행하고, 성공하면 그 결과 스택에서 $`q`를 실행하는 것과 같다. 기호 $`>>=`는 이 “성공하면 넘기고, 실패하면 그 오류를 그대로 돌려준다”를 적는다. $`\mathrm{ok}(v)>>=f`는 $`f(v)`이고, $`\mathrm{error}(d)>>=f`는 $`\mathrm{error}(d)`이다. 따름정리 6.4도 기억해 두자. $`p`가 오류로 끝나면 $`p++q`도 같은 오류로 끝나고 $`q`의 명령은 하나도 실행되지 않는다. Lean에서는 두 정리를 앞 장의 선언 그대로 받는다. 아래 블록은 6장의 `run_append`와 5장의 `opt_equiv`의 진술을 차례로 보인다.

```lean (name := earlierTheorems)
#check @run_append
#check @opt_equiv
```

```leanOutput earlierTheorems
run_append : ∀ (ρ : Env) (first second : List Instr) (stack : Stack),
  run ρ (first ++ second) stack = run ρ first stack >>= run ρ second
```

```leanOutput earlierTheorems
opt_equiv : ∀ (e : Expr), opt e ≈ e
```

실행 결과의 스택에는 함수를 담은 행렬이 들어 있어 Lean이 두 결과를 직접 비교하지 못한다. 그래서 각 행렬을 모양과 행의 목록으로 바꿔 비교한다. 2장의 `observe`가 평가 결과에 한 일을 실행 결과에 하는 것이 6장의 `observeStack`이고, 이 장도 그것을 그대로 쓴다. 아래 블록은 관찰 `Observation`의 두 생성자와 `observeStack`의 타입을 보인다.

```lean (name := observeStackQuote)
#check @Observation.ok
#check @Observation.error
#check @observeStack
```

```leanOutput observeStackQuote
Observation.ok : List ((Nat × Nat) × List (List Int)) → Observation
```

```leanOutput observeStackQuote
Observation.error : VMError → Observation
```

```leanOutput observeStackQuote
observeStack : Except VMError Stack → Observation
```

# 번역 규칙과 $`E`의 두 코드
%%%
tag := "translation-rules"
%%%

6장에서 $`x+⟨B⟩`를 명령으로 옮길 때 독자는 나름의 규칙을 따랐다. 덧셈을 하려면 두 피연산자가 스택에 있어야 하므로, 왼쪽 피연산자의 값을 먼저 올리고 오른쪽 피연산자의 값을 그 위에 올린 뒤 $`\mathrm{add}`를 실행한다. 그 결과 맨 위에는 오른쪽 값이, 그 아래에는 왼쪽 값이 놓이는데, 이는 $`\mathrm{add}`가 피연산자를 읽는 순서와 맞는다. 전치도 마찬가지다. 자식의 값을 먼저 올리고 $`\mathrm{transpose}`를 실행한다. 이 규칙을 식의 네 가지 모양 각각에 대해 적으면 번역 함수가 된다. 식의 나무를 아래에서 위로, 덧셈에서는 왼쪽 가지부터 읽어 명령을 내는 이 방식은 Xavier Leroy의 컴파일러 검증 강의(_Compiler verification_)가 산술식을 스택 기계로 옮길 때 쓰는 번역을 따른다.

번역 $`G(e)`는 “스택이 무엇이든 그 위에 $`e`의 값 하나를 올리는 명령열”로 읽는다. 이 문장은 아직 정의가 아니라 바라는 성질이다. 정의는 아래의 등식 네 개이고, 그 정의가 이 성질을 실제로 갖는다는 것이 정리 7.2다.

*정의 7.1 (코드 생성).* 식 $`e`의 코드 $`G(e)`는 다음 네 등식으로 정의한다.

$$`\begin{gathered}G(⟨m⟩)=[\mathrm{push}\ m] \qquad G(x)=[\mathrm{load}\ x] \\ G(T(e))=G(e)++[\mathrm{transpose}] \qquad G(l+r)=G(l)++G(r)++[\mathrm{add}]\end{gathered}`

앞의 두 등식은 잎을 명령 하나로 옮긴다. 셋째 등식은 “자식 $`e`의 코드를 실행한 뒤 맨 위의 값을 전치한다”로 읽는다. 넷째 등식이 핵심이다. 이렇게 읽는다. “(1) $`G(l)`이 $`l`의 값을 올리고 (2) 그 위에서 $`G(r)`이 $`r`의 값을 올리면, (3) $`\mathrm{add}`가 맨 위의 $`r` 값을 오른쪽, 그 아래 $`l` 값을 왼쪽 피연산자로 꺼내 합을 놓는다.” (2)에서 $`G(r)`은 빈 스택이 아니라 $`l`의 값이 이미 놓인 스택에서 시작한다. 이 사실이 §7.2의 질문이 된다. 또 $`++`는 결합법칙을 만족하므로 넷째 등식의 우변은 괄호 없이 적었다. Lean에서는 왼쪽부터 묶여 $`(G(l)++G(r))++[\mathrm{add}]`이고, 이 차이가 §7.3에서 한 번 문제가 된다.

$`E`에 정의를 적용해 보자. 바깥에서부터 등식을 하나씩 쓰면 다음과 같다.

$$`\begin{aligned}G(T(T(x+⟨B⟩)))&=G(T(x+⟨B⟩))++[\mathrm{transpose}] \\ &=G(x+⟨B⟩)++[\mathrm{transpose}]++[\mathrm{transpose}] \\ &=G(x)++G(⟨B⟩)++[\mathrm{add}]++[\mathrm{transpose}]++[\mathrm{transpose}] \\ &=[\mathrm{load}\ x,\ \mathrm{push}\ B,\ \mathrm{add},\ \mathrm{transpose},\ \mathrm{transpose}]\end{aligned}`

원래 $`E`의 코드는 명령 다섯 개다. 5장에서 접은 식은 $`\mathrm{opt}(E)=x+⟨B⟩`이므로 그 코드는 셋째 줄의 앞부분, 곧 $`G(\mathrm{opt}(E))=[\mathrm{load}\ x,\ \mathrm{push}\ B,\ \mathrm{add}]`의 세 명령이다. 6장에서 손으로 쓴 명령과 같다. 접기 전과 후의 코드는 끝의 $`\mathrm{transpose}` 두 개만 다르다.

도입의 첫 질문을 이 코드로 따라가자. $`x=A`, 시작 스택은 $`[D]`이고, 호출자는 $`G(\mathrm{opt}(E))` 뒤에 $`[\mathrm{transpose}]`를 붙였다. 아래 표는 명령 하나를 실행할 때마다 스택을 적은 것이다. 오른쪽 열은 접기 전의 다섯 명령을 같은 자리에 넣었을 때다.

:::table +header
*
  * 실행한 명령
  * $`G(\mathrm{opt}(E))++[\mathrm{transpose}]`
  * $`G(E)++[\mathrm{transpose}]`
*
  * (시작)
  * $`[D]`
  * $`[D]`
*
  * $`\mathrm{load}\ x`
  * $`[A,D]`
  * $`[A,D]`
*
  * $`\mathrm{push}\ B`
  * $`[B,A,D]`
  * $`[B,A,D]`
*
  * $`\mathrm{add}`
  * $`[S,D]`　(생성 코드 끝)
  * $`[S,D]`
*
  * $`\mathrm{transpose}`
  * $`[τ(S),D]`　(호출자의 명령)
  * $`[τ(S),D]`
*
  * $`\mathrm{transpose}`
  * —
  * $`[S,D]`　(생성 코드 끝)
*
  * $`\mathrm{transpose}`
  * —
  * $`[τ(S),D]`　(호출자의 명령)
:::

$`\mathrm{add}`는 맨 위의 $`B`를 오른쪽, 그 아래 $`A`를 왼쪽으로 더해 $`A+B=S`를 놓는다. 생성 코드가 끝나는 순간의 스택은 두 열 모두 $`[S,D]`다. 시작 스택 $`[D]` 위에 소스의 값 $`S` 하나가 올라갔고, $`D`는 한 번도 읽히지 않았다. 그다음 호출자의 $`\mathrm{transpose}`가 $`S`를 $`τ(S)=[[−1,2],[0,3],[1,4]]`로 바꾼다. 최종 스택은 두 열 모두 $`[τ(S),D]`다. 오른쪽 열은 중간에 $`[τ(S),D]`를 한 번 더 거치지만, 생성 코드가 호출자에게 넘기는 스택과 최종 결과는 같다.

$`x=D`이면 같은 코드가 다르게 끝난다. $`\mathrm{load}\ x` 뒤 스택은 $`[D,D]`, $`\mathrm{push}\ B` 뒤에는 $`[B,D,D]`다. $`\mathrm{add}`는 왼쪽 $`D`(3×1)와 오른쪽 $`B`(2×3)를 더하려다 $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`으로 실패한다. 따름정리 6.4에 따라 호출자의 $`\mathrm{transpose}`는 실행되지 않는다. 감싼 오류 $`\mathrm{mismatch}(3×1,\,2×3)`은 소스 $`E`가 $`ρ_D`에서 내는 첫 오류와 모양의 순서까지 같다. 두 질문의 답은 이렇다. 성공하면 저장한 $`D`가 남고, 실패하면 호출자의 명령은 시작하지 않는다.

Lean의 `compile`은 정의 7.1의 네 등식과 한 줄씩 대응한다. 왼쪽의 패턴이 식의 생성자이고 오른쪽이 등식의 우변이다.

```lean (name := compile)
def compile : Expr → List Instr
  | .lit m => [.push m]
  | .var x => [.load x]
  | .trans e => compile e ++ [.transpose]
  | .add l r => compile l ++ compile r ++ [.add]
```

2·3장은 평가를 규칙(귀납 술어)과 함수 두 가지로 적었다. 규칙은 어떤 전제를 요구하고 어떤 전제를 요구하지 않는지까지 드러내기 때문이었다. 번역은 함수 하나로 충분하다. 식 하나에 코드는 정확히 하나이고, 번역 자체는 실패하지 않는다. 실패할 수 있는 것은 코드의 _실행_이며, 그 의미는 6장의 $`\mathrm{run}`이 이미 정했다. 이 장에서 증명할 것은 모두 “$`G(e)`를 실행하면 무엇이 나오는가”에 관한 등식이다. 번역이 코드 조각을 $`++`로 잇도록 정의한 것도 이 때문이다. 증명은 그 이음매마다 정리 6.3으로 실행을 자른다.

위의 손계산을 Lean으로 확인하자. 두 코드는 정의를 펼치면 바로 나오므로 `rfl`이다. 실행 결과는 `#guard`로 고정한다. 첫째 줄은 생성 코드가 끝난 순간의 스택 $`[S,D]`, 둘째 줄은 호출자의 전치까지 실행한 $`[τ(S),D]`다.

```lean (name := two_codes)
example : compile bigE =
    [.load "x", .push B, .add, .transpose, .transpose] := rfl

example : compile (opt bigE) = [.load "x", .push B, .add] := rfl
```

```lean (name := handRun)
#guard observeStack (run ρA (compile (opt bigE)) [D]) ==
  .ok [((2, 3), [[-1, 0, 1], [2, 3, 4]]), ((3, 1), [[2], [1], [0]])]

#guard observeStack (run ρA (compile (opt bigE) ++ [.transpose]) [D]) ==
  .ok [((3, 2), [[-1, 2], [0, 3], [1, 4]]), ((3, 1), [[2], [1], [0]])]
```

# 빈 스택 정리로는 부족한 이유
%%%
tag := "empty-stack"
%%%

6장은 사람이 고른 세 명령이 $`[D]`에서도 $`[B]`에서도 시작 스택을 건드리지 않고 그 위에 값 하나만 올린다는 것을 계산으로 보였다. 이 장이 증명하려는 것은 같은 성질을 _모든_ 식의 생성 코드에 대해서다. 그러려면 정리에서 시작 스택을 어떻게 다뤄야 할까? 가장 단순한 진술, 곧 빈 스택에서 시작하는 진술부터 시도해 보면 무엇이 모자란지 정확히 보인다. 가장 먼저 떠오르는 진술은 이렇다. “$`\mathrm{eval}\ ρ\ e=\mathrm{ok}(m)`이면 $`\mathrm{run}\ ρ\ (G(e))\ []=\mathrm{ok}([m])`이고, $`\mathrm{eval}\ ρ\ e=\mathrm{error}(d)`이면 $`\mathrm{error}(\mathrm{eval}(d))`이다.” 이 진술은 참이다. 그러나 식에 대한 귀납으로는 증명할 수 없다. 오른쪽 피연산자가 그 자체로 덧셈인 식에서 이유를 보자.

```lean (name := nested)
def nested : Expr := .add (.lit B) (.add (.var "x") (.lit B))

example : compile nested = [.push B, .load "x", .push B, .add, .add] := rfl
```

$`\mathrm{nested}=⟨B⟩+(x+⟨B⟩)`의 코드는 $`G(⟨B⟩)=[\mathrm{push}\ B]` 뒤에 오른쪽 식의 코드 $`[\mathrm{load}\ x,\ \mathrm{push}\ B,\ \mathrm{add}]`가 오고, 마지막에 바깥 $`\mathrm{add}`가 온다. $`ρ_A`에서 빈 스택으로 실행하면 스택은 $`[B]`, $`[A,B]`, $`[B,A,B]`, $`[S,B]`를 거쳐, 마지막 $`\mathrm{add}`가 $`B+S`를 놓아 $`[[0,1,2],[3,4,5]]` 하나가 남는다. 오른쪽 식의 코드가 시작하는 순간 스택은 $`[]`가 아니라 $`[B]`다. 오른쪽 식의 세 명령이 하는 일은 이 $`B` 위에 $`S`를 올리는 것이다.

빈 스택 진술을 $`e`에 대한 귀납으로 증명하려 하면 덧셈 경우에서 막힌다. 귀납가정은 자식에 대해서도 빈 스택만 말한다. 오른쪽 자식 $`r`에 대해서는 “$`G(r)`을 $`[]`에서 실행하면 $`[b]`가 된다”를 준다. 그런데 필요한 것은 “$`G(r)`을 $`[a]`에서 실행하면 $`[b,a]`가 된다”이다. 귀납가정이 말하지 않는 스택에서 자식의 코드가 실행되는 것이다. 전치 경우에는 이 문제가 없다. $`G(T(c))`에서 자식의 코드 $`G(c)`는 부모와 같은 스택에서 시작하기 때문이다. 문제는 덧셈의 오른쪽 가지에만 생긴다.

해법은 진술을 강하게 만드는 것이다. 시작 스택을 $`[]`로 고정하지 않고 임의의 $`s`로 둔다. 그러면 귀납가정도 임의의 스택에 대해 말하므로, 오른쪽 가지에서는 $`s` 자리에 $`a::s`를 넣어 쓸 수 있다. 증명할 진술이 강해졌는데 증명은 오히려 가능해졌다. _The Hitchhiker’s Guide to Logical Verification_(이하 _Hitchhiker’s Guide_) 6.7절이 짝수 술어로 보이는 귀납가정 강화와 같은 현상이며, 6장이 정리 6.3을 증명할 때 시작 스택을 `generalizing`으로 일반화한 것과도 같은 이유다. 빈 스택 진술은 강한 진술에 $`s=[]`를 넣은 따름이 된다.

호출자 쪽에서도 같은 일반화가 필요하다. 도입의 호출자는 스택에 $`D`를 저장해 두었고 코드 뒤에 $`\mathrm{transpose}`를 붙였다. 빈 스택 진술은 이 호출에 대해 아무 말도 하지 않는다. 호출자의 시작 스택 $`s`와 호출자가 뒤에 붙인 코드 $`k`, 두 가지를 모두 다뤄야 한다. 이 장은 둘을 차례로 다룬다. 먼저 정리 7.2가 $`k` 없이 임의의 $`s`에서 생성 코드만 실행한 결과를 말한다. 이어 정리 7.3이 $`k`를 붙이고 최적화까지 끼운다. $`k`를 다루는 일은 정리 6.3이 한 번에 맡으므로 새 귀납이 필요 없다.

# 생성 코드와 시작 스택
%%%
tag := "compile-stack"
%%%

정리의 결론을 먼저 문장으로 적자. 소스가 $`m`으로 성공하면 생성 코드는 시작 스택 $`s` 위에 $`m` 하나를 올리고 $`s`는 건드리지 않는다. 소스가 첫 오류 $`d`로 실패하면 생성 코드는 그 오류를 기계 오류 $`\mathrm{eval}(d)`로 감싸 실패한다. 이 문장을 그대로 등식으로 쓴 것이 정리 7.2다. 우변은 소스의 평가 결과에 따라 두 가지로 갈린다.

*정리 7.2 (생성 코드와 시작 스택).* 모든 환경 $`ρ`, 식 $`e`, 스택 $`s`에 대해, $`\mathrm{eval}\ ρ\ e=\mathrm{ok}(m)`이면 $`\mathrm{run}\ ρ\ (G(e))\ s=\mathrm{ok}(m::s)`이고, $`\mathrm{eval}\ ρ\ e=\mathrm{error}(d)`이면 $`\mathrm{run}\ ρ\ (G(e))\ s=\mathrm{error}(\mathrm{eval}(d))`이다.

_증명._ $`e`에 대한 구조적 귀납이다. 귀납가정은 *모든* 스택에 대해 성립하는 진술로 둔다. 곧 자식 $`c`에 대한 귀납가정은 “모든 $`s'`에 대해 $`G(c)`를 $`s'`에서 실행한 결과가 위와 같다”이다.

_경우 $`⟨m⟩`._ $`G(⟨m⟩)=[\mathrm{push}\ m]`이다. 한 걸음 실행하면 $`\mathrm{ok}(m::s)`이고, $`\mathrm{eval}\ ρ\ ⟨m⟩=\mathrm{ok}(m)`이다. 양변이 같다.

_경우 $`x`._ $`G(x)=[\mathrm{load}\ x]`를 실행하면 $`\mathrm{ok}(ρ(x)::s)`이고, $`\mathrm{eval}\ ρ\ x=\mathrm{ok}(ρ(x))`이다.

_경우 $`T(c)`._ $`G(T(c))=G(c)++[\mathrm{transpose}]`이다. 정리 6.3으로 실행을 이음매에서 자르면 $`\mathrm{run}\ ρ\ (G(c))\ s>>=\mathrm{run}\ ρ\ [\mathrm{transpose}]`이다. 앞부분에 $`s`에서의 귀납가정을 쓰고 $`c`의 결과로 나눈다. $`c`가 $`\mathrm{error}(d)`로 실패하면 앞부분이 $`\mathrm{error}(\mathrm{eval}(d))`이고 $`>>=`가 이 오류를 그대로 돌려준다. $`T(c)`도 같은 $`d`로 실패하므로 맞다. $`c`가 $`m`으로 성공하면 앞부분이 $`\mathrm{ok}(m::s)`이고, 이어서 $`\mathrm{transpose}`가 맨 위를 바꿔 $`\mathrm{ok}(τ(m)::s)`이다. $`T(c)`의 값은 $`τ(m)`이므로 맞다.

_경우 $`l+r`._ $`G(l+r)=G(l)++(G(r)++[\mathrm{add}])`로 묶는다($`++`의 결합법칙). 정리 6.3으로 $`G(l)`과 나머지를 자르고, 앞부분에 $`s`에서의 귀납가정을 쓴다.

* _$`l`이 $`\mathrm{error}(d)`로 실패하면_ 앞부분이 $`\mathrm{error}(\mathrm{eval}(d))`이고 나머지는 실행되지 않는다. 소스도 오른쪽을 보지 않고 $`d`로 실패한다(3장의 왼쪽 실패 규칙).
* _$`l`이 $`a`로 성공하면_ 앞부분이 $`\mathrm{ok}(a::s)`이고, 남은 일은 $`G(r)++[\mathrm{add}]`를 스택 $`a::s`에서 실행하는 것이다. 정리 6.3으로 다시 자르고, $`G(r)`에 귀납가정을 쓴다. 이때 귀납가정을 쓰는 스택이 $`s`가 아니라 $`a::s`다. 증명 첫머리에서 귀납가정을 모든 스택에 대해 둔 것이 여기서 쓰인다.
  * _$`r`이 $`\mathrm{error}(d)`로 실패하면_ $`\mathrm{add}`는 실행되지 않고 결과는 $`\mathrm{error}(\mathrm{eval}(d))`이다. 소스도 왼쪽이 성공하고 오른쪽이 실패하는 규칙에 따라 $`d`로 실패한다.
  * _$`r`이 $`b`로 성공하면_ 스택은 $`b::a::s`이고 남은 명령은 $`\mathrm{add}` 하나다. $`\mathrm{add}`는 맨 위의 $`b`를 오른쪽, 그 아래 $`a`를 왼쪽으로 읽어 $`a+b`를 계산한다. 모양이 같으면 합 $`m`을 $`s` 위에 놓아 $`\mathrm{ok}(m::s)`이고, 다르면 $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(\mathrm{shape}\ a,\ \mathrm{shape}\ b)))`이다. 소스의 덧셈도 같은 $`a`, $`b`를 같은 순서로 더하므로 두 결과가 맞는다. □

덧셈의 마지막 경우에서 두 가지 순서가 맞아떨어졌다는 점을 짚어 두자. 하나는 어느 자식을 먼저 계산하는가다. 소스는 왼쪽부터 평가하고, 코드는 $`G(l)`을 먼저 실행한다. 둘째는 두 값 가운데 어느 것을 왼쪽 피연산자로 읽는가다. 소스는 $`l`의 값을 왼쪽에 두고, $`\mathrm{add}`는 스택 아래쪽 값, 곧 먼저 올라간 $`a`를 왼쪽으로 읽는다. 둘 중 하나라도 어긋나면 성공하는 입력에서는 차이가 드러나지 않아도 오류의 내용이 달라진다. §7.5가 그 예를 보인다.

귀납가정과 정리 6.3이 어디서 쓰였는지 표로 모으면 다음과 같다.

:::table +header
*
  * 경우
  * 정리 6.3으로 자르는 이음매
  * 귀납가정을 쓰는 스택
*
  * $`⟨m⟩`, $`x`
  * 없음 (명령 하나)
  * 없음
*
  * $`T(c)`
  * $`G(c)` ∣ $`[\mathrm{transpose}]`
  * $`c`에 대해 $`s`
*
  * $`l+r`
  * $`G(l)` ∣ $`G(r)++[\mathrm{add}]`, 이어서 $`G(r)` ∣ $`[\mathrm{add}]`
  * $`l`에 대해 $`s`, $`r`에 대해 $`a::s`
:::

§7.2의 $`\mathrm{nested}`로 덧셈 경우를 확인하자. $`ρ_A`, 시작 스택 $`[]`에서 왼쪽 $`⟨B⟩`의 코드가 $`[B]`를 남긴다. 오른쪽 $`x+⟨B⟩`의 코드는 $`a::s=[B]`에서 시작하고, 오른쪽 식에 대한 정리 7.2(그 식의 값이 $`S`이므로)가 $`[S,B]`를 준다. 마지막 $`\mathrm{add}`가 $`B+S`를 놓는다. $`ρ_D`에서는 오른쪽 식이 $`\mathrm{mismatch}(3×1,\,2×3)`으로 실패하므로 오른쪽 코드가 $`[B]` 위에서 같은 오류로 실패하고, 바깥 $`\mathrm{add}`는 실행되지 않는다. 소스 $`\mathrm{nested}`도 $`ρ_D`에서 같은 첫 오류를 낸다.

정리 7.2에서 곧바로 나오는 사실이 하나 있다. 우변의 두 가지 어디에도 $`\mathrm{stackUnderflow}`가 없다.

*따름 (생성 코드는 스택 부족을 내지 않는다).* 모든 $`ρ`, $`e`, $`s`, $`n`에 대해 $`\mathrm{run}\ ρ\ (G(e))\ s≠\mathrm{error}(\mathrm{stackUnderflow}(n))`이다.

_증명._ 정리 7.2에 따라 결과는 $`\mathrm{ok}(m::s)` 아니면 $`\mathrm{error}(\mathrm{eval}(d))`이다. 앞의 것은 오류가 아니고, 뒤의 것은 생성자가 다른 오류다. □

이 따름은 시작 스택이 비어 있어도, 입력의 모양이 맞지 않아도 성립한다. 생성 코드 안의 $`\mathrm{add}`는 언제나 $`G(l)`과 $`G(r)`이 각각 하나씩 올린 두 값 위에서 실행되고, $`\mathrm{transpose}`는 $`G(c)`가 올린 값 위에서 실행되기 때문이다. 생성 코드는 자기가 쓸 값을 스스로 마련한다. 그러므로 실행 전체에서 스택 부족이 났다면, 그 원인은 생성 코드 바깥, 곧 호출자의 코드에 있다. §7.6에서 이 사실을 쓴다.

Lean 증명은 같은 경우를 같은 순서로 나눈다. 진술의 우변에는 `match`가 있다. 결론이 소스의 평가 결과에 따라 갈린다는 것을 진술 안에서 직접 적은 것이다. 증명 안에서 `cases eval ρ c`를 쓰면 목표 안의 `eval ρ c`가 모두 한 생성자로 바뀌어 `match`가 한 가지로 계산된다. 4장에서 `cases eval ρ d with`가 한 일과 같다.

```lean (name := compile_stack)
theorem compile_stack (ρ : Env) (e : Expr) (s : Stack) :
    run ρ (compile e) s =
      match eval ρ e with
      | .ok m => .ok (m :: s)
      | .error d => .error (.eval d) := by
  induction e generalizing s with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    rw [compile, run_append, ih]
    simp only [eval]
    cases eval ρ c <;> rfl
  | add l r ihL ihR =>
    rw [compile, List.append_assoc, run_append, ihL]
    simp only [eval]
    cases eval ρ l with
    | error d => rfl
    | ok a =>
      change run ρ (compile r ++ [.add]) (a :: s) = _
      rw [run_append, ihR]
      cases eval ρ r with
      | error d => rfl
      | ok b =>
        change run ρ [.add] (b :: a :: s) =
          match addMatrices a b with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d)
        simp only [run, step]
        cases addMatrices a b <;> rfl
```

산문 증명의 각 단계가 Lean의 어느 줄인지 표로 대응시키면 다음과 같다.

:::table +header
*
  * 산문 증명
  * Lean 코드
*
  * $`e`에 대한 귀납, 귀납가정은 모든 스택에 대해
  * `induction e generalizing s with`
*
  * 잎: 명령 하나를 실행한다
  * `| lit m => rfl`, `| var x => rfl`
*
  * $`T(c)`: 정리 6.3으로 자르고 $`s`에서 귀납가정
  * `rw [compile, run_append, ih]`
*
  * $`T(c)`: $`c`의 결과로 두 경우
  * `simp only [eval]`, `cases eval ρ c <;> rfl`
*
  * $`l+r`: 결합법칙, 정리 6.3, $`s`에서 왼쪽 귀납가정
  * `rw [compile, List.append_assoc, run_append, ihL]`
*
  * $`l`의 결과로 나눈다
  * `cases eval ρ l with`
*
  * $`a::s`에서 정리 6.3과 오른쪽 귀납가정
  * `change run ρ (compile r ++ [.add]) (a :: s) = _`, `rw [run_append, ihR]`
*
  * $`r`의 결과로 나눈다
  * `cases eval ρ r with`
*
  * $`b::a::s`에서 $`\mathrm{add}` 한 걸음, $`a+b`의 결과로 나눈다
  * `change run ρ [.add] (b :: a :: s) = …`, `simp only [run, step]`, `cases addMatrices a b <;> rfl`
:::

처음 보는 조합 기호가 하나 있다. `t₁ <;> t₂`는 “`t₁`을 실행한 뒤 그것이 남긴 모든 목표에 `t₂`를 실행한다”는 뜻이다. `cases eval ρ c`는 성공과 실패 두 목표를 남기고, 두 목표 모두 정의를 계산하면 양변이 같아지므로 `rfl` 하나로 닫힌다. 같은 `rfl`을 두 번 쓰지 않으려고 이 기호를 쓴다. 두 가지의 증명이 서로 다를 때에는 `cases … with`로 가지마다 따로 쓴다. 덧셈 가지가 그렇다.

덧셈 가지의 두 `change`는 산문의 “남은 일은 … 스택 $`a::s`에서 실행하는 것이다”에 해당한다. 앞 줄들이 끝난 뒤 목표의 왼쪽은 `Except.ok (a :: s) >>= run ρ (compile r ++ [.add])` 꼴인데, 이것은 정의상 `run ρ (compile r ++ [.add]) (a :: s)`와 같다. `change`로 그 모양을 적어 두어야 다음 `rw [run_append]`가 이음매를 찾는다. 마지막 `change`는 우변에 남은 소스 쪽 계산도 `addMatrices a b`에 대한 `match`로 적어, 양쪽을 같은 식의 결과로 나눌 수 있게 한다.

따름의 Lean 증명은 두 줄이다. 정리 7.2로 실행을 `match`로 바꾸고, 소스의 결과로 나눈 두 가지에서 가정 `h`가 서로 다른 생성자의 등식임을 `cases h`가 확인한다. 여기서도 `<;>`가 세 전술을 두 가지에 차례로 적용한다.

```lean (name := compile_no_underflow)
theorem compile_no_underflow (ρ : Env) (e : Expr) (s : Stack) (n : Nat) :
    run ρ (compile e) s ≠ .error (.stackUnderflow n) := by
  rw [compile_stack]
  cases eval ρ e <;> intro h <;> cases h
```

이 증명에서 걸리기 쉬운 곳이 두 군데 있다. 첫째는 §7.2에서 본 일반화다. `generalizing s` 없이 귀납하면 오른쪽 귀납가정 `ihR`은 처음 받은 스택 `s`에 대해서만 말한다. 그런데 오른쪽 코드는 `a :: s`에서 실행된다. 아래 조각은 그 상황을 따로 떼어 낸 것이다. 목표에는 `run ρ (compile r) (a :: s)`가 있고 `ihR`의 왼쪽은 `run ρ (compile r) s`이므로 `rw [ihR]`가 패턴을 찾지 못한다. `fail_if_success`가 이 실패를 고정한다. 이 목표를 닫을 수 있는 것은 임의의 스택에 대해 진술한 정리 7.2 자신뿐이다. 첫 줄의 `set_option`은 가정이 `fail_if_success` 안에서만 쓰여 생기는 미사용 경고를 끈다. 다음 조각도 같다.

```lean (name := pitfall_generalize)
set_option linter.unusedVariables false in
example (ρ : Env) (r : Expr) (s : Stack) (a : Matrix)
    (ihR : run ρ (compile r) s =
      match eval ρ r with
      | .ok m => .ok (m :: s)
      | .error d => .error (.eval d)) :
    run ρ (compile r) (a :: s) =
      match eval ρ r with
      | .ok m => .ok (m :: a :: s)
      | .error d => .error (.eval d) := by
  fail_if_success rw [ihR]
  exact compile_stack ρ r (a :: s)
```

둘째는 이음매의 위치다. Lean의 `++`는 왼쪽부터 묶이므로 `compile (.add l r)`는 `(compile l ++ compile r) ++ [.add]`이다. 여기에 바로 `rw [run_append]`를 쓰면 실행이 `compile l ++ compile r`와 `[.add]` 사이에서 잘린다. 그러면 목표에 `run ρ (compile l) …`가 나타나지 않아 왼쪽 귀납가정을 쓸 수 없다. 아래 조각이 그 실패를 보인다. 정리 7.2의 증명은 먼저 `List.append_assoc`로 괄호를 `compile l ++ (compile r ++ [.add])`로 옮겨, 첫 이음매가 왼쪽 코드 바로 뒤에 오게 한다. 산문 증명의 “결합법칙으로 묶는다”가 이 줄이다.

```lean (name := pitfall_assoc)
set_option linter.unusedVariables false in
example (ρ : Env) (l r : Expr) (s : Stack)
    (ihL : ∀ s', run ρ (compile l) s' =
      match eval ρ l with
      | .ok m => .ok (m :: s')
      | .error d => .error (.eval d)) :
    run ρ (compile (.add l r)) s =
      match eval ρ (.add l r) with
      | .ok m => .ok (m :: s)
      | .error d => .error (.eval d) := by
  rw [compile, run_append]
  fail_if_success rw [ihL]
  rw [← run_append]
  exact compile_stack ρ (.add l r) s
```

# 최적화와 후속 코드
%%%
tag := "optimized-continuation"
%%%

이제 도입의 호출자에게 돌아가자. 호출자는 5장의 최적화기를 거친 식의 코드 $`G(\mathrm{opt}(e))`를 받아 자기 스택 $`s` 위에서 실행하고, 그 뒤에 자기 코드 $`k`를 잇는다. 호출자가 알고 싶은 것은 $`k`가 어떤 스택에서 시작하는지, 또는 $`k`가 시작조차 하지 않는지다. 답은 소스 $`e`, 곧 최적화하기 _전_의 식만 보고 말할 수 있어야 한다. 프로그래머가 쓴 것은 $`e`이기 때문이다.

*정리 7.3 (최적화한 코드와 후속 실행).* 모든 환경 $`ρ`, 식 $`e`, 스택 $`s`, 명령열 $`k`에 대해, $`\mathrm{eval}\ ρ\ e=\mathrm{ok}(m)`이면 $`\mathrm{run}\ ρ\ (G(\mathrm{opt}(e))++k)\ s=\mathrm{run}\ ρ\ k\ (m::s)`이고, $`\mathrm{eval}\ ρ\ e=\mathrm{error}(d)`이면 $`\mathrm{run}\ ρ\ (G(\mathrm{opt}(e))++k)\ s=\mathrm{error}(\mathrm{eval}(d))`이다.

“소스가 $`m`으로 성공하면 $`k`는 $`m`이 올라간 스택 $`m::s`에서 시작하고, 실패하면 $`k`는 시작하지 않고 소스의 첫 오류가 결과가 된다”로 읽는다. 앞의 경우 최종 결과는 $`k`가 정한다. $`k`가 실패할 수도 있다는 뜻이다. 정리는 $`k`의 결과를 대신 계산하지 않는다. $`k`가 받는 입력을 정확히 말해 줄 뿐이다.

_증명._ 세 정리를 차례로 쓰는 등식의 사슬이다. 새 귀납은 없다.

$$`\begin{aligned}&\mathrm{run}\ ρ\ (G(\mathrm{opt}(e))++k)\ s && \\ &=\mathrm{run}\ ρ\ (G(\mathrm{opt}(e)))\ s>>=\mathrm{run}\ ρ\ k && (6.3) \\ &=R_{\mathrm{opt}(e)}>>=\mathrm{run}\ ρ\ k && (7.2) \\ &=R_{e}>>=\mathrm{run}\ ρ\ k && (5.3)\end{aligned}`

각 줄 오른쪽의 괄호 안 수는 그 줄이 쓰는 정리의 번호다. 여기서 $`R_u`는 정리 7.2의 우변, 곧 $`\mathrm{eval}\ ρ\ u`가 $`\mathrm{ok}(m)`이면 $`\mathrm{ok}(m::s)`이고 $`\mathrm{error}(d)`이면 $`\mathrm{error}(\mathrm{eval}(d))`인 값이다. 첫 줄은 생성 코드와 후속 코드를 이음매에서 자른다. 둘째 줄은 정리 7.2를 원래 식이 아니라 최적화한 식 $`\mathrm{opt}(e)`에 쓴다. 정리 7.2는 모든 식에 대해 성립하므로 그래도 된다. 셋째 줄은 정리 5.3이 주는 $`\mathrm{eval}\ ρ\ (\mathrm{opt}(e))=\mathrm{eval}\ ρ\ e`로 $`R_{\mathrm{opt}(e)}`를 $`R_e`로 바꾼다. 마지막으로 $`>>=`를 계산한다. 소스가 $`m`으로 성공하면 $`\mathrm{ok}(m::s)>>=\mathrm{run}\ ρ\ k=\mathrm{run}\ ρ\ k\ (m::s)`이고, $`d`로 실패하면 $`\mathrm{error}(\mathrm{eval}(d))`가 그대로 남는다. □

세 줄이 각각 결과 하나씩을 인용한다. 6장의 정리 6.3은 코드를 자를 수 있게 하고, 이 장의 정리 7.2는 생성 코드의 실행을 소스의 평가로 바꾸고, 5장의 정리 5.3은 최적화가 그 평가를 바꾸지 않음을 보장한다. 정리 5.3이 등장하는 곳은 셋째 줄 하나뿐이다. 그 줄을 빼면 최적화하지 않은 코드 $`G(e)++k`에 대한 같은 정리가 남는다. 정리 6.3과 정리 7.2만으로 증명되는 이 정리는 연습 [C07-PLAIN](chapter-07/index.html#C07-PLAIN)에서 직접 쓴다.

Lean에서는 종이 위의 사슬을 `calc`로 그대로 옮긴다. `calc`의 첫 줄은 출발하는 식과 첫 등식을 적고, 이어지는 줄은 `_ = e := h` 꼴이고, `e`는 다음 식, `h`는 그 근거다. 밑줄 `_`은 바로 앞 줄의 오른쪽 식을 가리킨다. 각 줄의 근거가 종이 위 괄호 안의 정리 번호에 해당한다.

```lean (name := optimized_after)
theorem optimized_after (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile (opt e) ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error d => .error (.eval d) := by
  calc run ρ (compile (opt e) ++ k) s
      = (run ρ (compile (opt e)) s >>= run ρ k) := run_append ρ _ k s
    _ = ((match eval ρ (opt e) with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d)) >>= run ρ k) := by rw [compile_stack]
    _ = (match eval ρ e with
          | .ok m => run ρ k (m :: s)
          | .error d => .error (.eval d)) := by
        rw [opt_equiv e ρ]
        cases eval ρ e <;> rfl
```

:::disclosure
Lean 4 형식화 · `Chapter07.optimized_after`

동반 모듈 `ToyJaxBook.Core.Ch07`는 최적화와 임의의 후속 코드를 포함한 컴파일러 정확성을 `optimized_after`로 증명한다. [전체 증명 보기](lean/Ch07.html#optimized_after).
:::

첫 줄의 근거는 정리 6.3을 그대로 적용한 항 `run_append ρ _ k s`다. 둘째 줄은 `rw [compile_stack]`가 왼쪽의 실행을 정리 7.2의 `match`로 바꾸면 양변이 같아져 끝난다. 셋째 줄은 `opt_equiv e ρ`, 곧 정리 5.3을 환경 `ρ`에 적용한 등식 `eval ρ (opt e) = eval ρ e`로 `match`의 대상을 바꾸고, 소스의 결과로 나눈 두 가지를 `rfl`로 닫는다. 정의 4.1의 $`≈`가 “모든 $`ρ`에 대해”로 시작하므로 `opt_equiv e`에 환경 `ρ`를 넘기면 그 환경의 등식이 된다.

둘째 줄에는 Lean이 진술 안의 `match`를 다루는 방식에서 오는 함정이 숨어 있다. Lean은 `match`를 만날 때마다 그것을 계산하는 보조 함수를 하나씩 만든다. 이 줄에서 `rw`만으로 끝나는 것은 같은 파일의 정리 7.2가 이미 같은 모양의 `match`를 만들어 두어 Lean이 그 보조 함수를 다시 쓰기 때문이다. 다른 파일에서 같은 `calc`를 쓰면 두 `match`가 서로 다른 보조 함수(예컨대 `compile_stack.match_1`과 새 정리의 `match_1`)가 된다. 그러면 화면에는 양변이 똑같이 보이는데도 `rw`가 끝에 시도하는 약한 `rfl`이 목표를 닫지 못한다. 이때는 `rfl`을 한 번 더 쓰면 된다. 두 보조 함수는 펼치면 같은 정의이기 때문이다. [C07-PLAIN 풀이](chapter-07/index.html#sol-C07-PLAIN)가 그 예다.

장 첫머리의 호출을 포함해, 같은 생성 코드를 세 가지 방식으로 호출해 보자. 정리 7.3은 각 호출에서 후속 코드가 무엇을 받는지 말해 준다.

:::table +header
*
  * $`x`
  * 시작 스택 $`s`
  * 후속 코드 $`k`
  * 정리 7.3이 말하는 것
  * 최종 결과
*
  * $`A`
  * $`[D]`
  * $`[\mathrm{transpose}]`
  * $`k`를 $`[S,D]`에서 실행한다
  * $`\mathrm{ok}([τ(S),D])`
*
  * $`A`
  * $`[]`
  * $`[\mathrm{add}]`
  * $`k`를 $`[S]`에서 실행한다
  * $`\mathrm{error}(\mathrm{stackUnderflow}(2))`
*
  * $`D`
  * $`[]`
  * $`[\mathrm{add}]`
  * 소스 오류. $`k`는 실행하지 않는다
  * $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`
:::

첫째 호출은 §7.1에서 손으로 실행한 것이다. 둘째 호출은 소스가 성공했는데도 전체가 실패한다. 생성 코드가 끝난 스택에는 $`S` 하나뿐이고, 후속 $`\mathrm{add}`가 값을 둘 꺼내려다 실패한다. 이 실패는 소스나 번역의 잘못이 아니라 호출자가 피연산자를 하나만 준비한 잘못이다. 셋째 호출은 같은 후속 코드인데 오류가 다르다. 소스가 먼저 실패하므로 후속 $`\mathrm{add}`는 시작하지 않는다. 아래 `#guard` 세 줄이 표의 마지막 열을 고정한다.

```lean (name := three_calls)
#guard observeStack (run ρA (compile (opt bigE) ++ [.transpose]) [D]) ==
  .ok [((3, 2), [[-1, 2], [0, 3], [1, 4]]), ((3, 1), [[2], [1], [0]])]
#guard observeStack (run ρA (compile (opt bigE) ++ [.add]) []) ==
  .error (.stackUnderflow 2)
#guard observeStack (run ρD (compile (opt bigE) ++ [.add]) []) ==
  .error (.eval (.shapeMismatch (3, 1) (2, 3)))
```

같은 결론을 다른 길로 얻을 수도 있다. 시작 스택 $`s`와 후속 코드 $`k`를 _함께_ 일반화한 진술 하나를 식에 대한 귀납으로 직접 증명하는 길이다. 그 진술은 정리 7.3에서 $`\mathrm{opt}`를 뺀 것과 같다. 진술과 증명은 아래 접기에 실었다.

:::disclosure
직접 귀납: `compile_correct_direct`의 Lean 증명

```lean
theorem compile_correct_direct (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile e ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error d => .error (.eval d) := by
  induction e generalizing s k with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    simp only [compile, List.append_assoc, List.cons_append, List.nil_append, ih, eval]
    cases eval ρ c <;> rfl
  | add l r ihL ihR =>
    simp only [compile, List.append_assoc, List.cons_append, List.nil_append, ihL, eval]
    cases eval ρ l with
    | error d => rfl
    | ok a =>
      change run ρ (compile r ++ .add :: k) (a :: s) = _
      rw [ihR]
      cases eval ρ r with
      | error d => rfl
      | ok b =>
        change (do
          let next ← step ρ .add (b :: a :: s)
          run ρ k next) =
            match addMatrices a b with
            | .ok m => run ρ k (m :: s)
            | .error d => .error (.eval d)
        simp only [step]
        cases addMatrices a b <;> rfl
```
:::

두 증명 모두 옳다. 이 장이 일을 둘로 나눈 데에는 이유가 있다. 직접 귀납의 덧셈 가지는 후속 코드를 `.add :: k`로 펼친 목표를 다뤄야 해서, 생성 코드가 무엇을 하는지와 호출자의 코드가 무엇을 하는지가 한 목표 안에 섞인다. 나눈 증명에서는 정리 7.2가 생성 코드만 다루므로 진술이 짧고, 앞의 따름처럼 생성 코드 자체의 성질을 곧바로 낸다. 호출자의 코드를 붙이는 일은 정리 6.3이 맡고, 최적화를 끼우는 일은 정리 5.3이 맡는다. 정리 7.3은 이 세 결과를 잇기만 하므로 귀납이 필요 없다. 같은 정리를 다른 코드 생성기에 대해 다시 세울 때에도 바뀌는 것은 정리 7.2 하나뿐이다.

# 왼쪽부터 번역해야 하는 이유
%%%
tag := "left-first-translation"
%%%

정의 7.1의 덧셈 등식에서 두 자식의 코드 순서를 바꿔 쓰는 실수를 생각해 보자. $`G'(l+r)=G'(r)++G'(l)++[\mathrm{add}]`인 번역이다. 다른 세 등식은 그대로 둔다. _Hitchhiker’s Guide_ 9.4절은 대입 규칙에서 변수 하나를 잘못 쓰면 의미론이 어떻게 달라지는지 보인다. 여기서는 등식 하나의 순서를 바꾼 실수가 어떤 정리를 어기는지 보자. Lean에서 이 번역은 `rightFirst`다.

```lean (name := rightFirst)
def rightFirst : Expr → List Instr
  | .lit m => [.push m]
  | .var x => [.load x]
  | .trans e => rightFirst e ++ [.transpose]
  | .add l r => rightFirst r ++ rightFirst l ++ [.add]
```

먼저 이 번역이 성공하는 입력에서는 결함을 드러내지 않는다는 것을 보자. $`G'(x+⟨B⟩)=[\mathrm{push}\ B,\ \mathrm{load}\ x,\ \mathrm{add}]`이므로 $`ρ_A`에서 $`\mathrm{add}`는 먼저 올라간 $`B`를 왼쪽, 위의 $`A`를 오른쪽으로 읽어 $`B+A`를 계산한다. 정수의 덧셈은 교환법칙을 만족하므로 $`B+A=A+B=S`다. 일반적으로도 그렇다. 두 행렬의 모양이 같으면 $`b+a`와 $`a+b`는 좌표마다 같은 정수이고, 모양이 같다는 조건도 대칭이다. 그래서 소스가 성공하는 모든 입력에서 `rightFirst`의 코드는 `compile`의 코드와 같은 스택을 남긴다. 아래 접기의 두 정리가 이를 증명한다.

:::disclosure
성공하는 입력의 `rightFirst`: `addMatrices_swap`과 `rightFirst_ok`의 Lean 증명

```lean
theorem addMatrices_swap {a b m : Matrix} (h : addMatrices a b = .ok m) :
    addMatrices b a = .ok m := by
  obtain ⟨ra, ca, fa⟩ := a
  obtain ⟨rb, cb, fb⟩ := b
  unfold addMatrices at h ⊢
  by_cases hr : ra = rb
  · subst hr
    by_cases hc : ca = cb
    · subst hc
      simp only [↓reduceDIte] at h ⊢
      rw [← h]
      congr 2
      funext i j
      exact Int.add_comm _ _
    · simp [hc] at h
  · simp [hr] at h
```

```lean
theorem rightFirst_ok (ρ : Env) (e : Expr) (m : Matrix) (s : Stack)
    (h : eval ρ e = .ok m) : run ρ (rightFirst e) s = .ok (m :: s) := by
  induction e generalizing m s with
  | lit m' => cases h; rfl
  | var x => cases h; rfl
  | trans c ih =>
    cases hc : eval ρ c with
    | error d =>
      rw [show eval ρ (.trans c) = (eval ρ c).map transpose from rfl, hc] at h
      cases h
    | ok n =>
      rw [show eval ρ (.trans c) = (eval ρ c).map transpose from rfl, hc] at h
      cases h
      rw [rightFirst, run_append, ih n s hc]
      rfl
  | add l r ihL ihR =>
    cases hl : eval ρ l with
    | error d =>
      simp only [eval, hl] at h
      cases h
    | ok a =>
      cases hr : eval ρ r with
      | error d =>
        simp only [eval, hl, hr] at h
        cases h
      | ok b =>
        simp only [eval, hl, hr] at h
        change addMatrices a b = .ok m at h
        rw [rightFirst, List.append_assoc, run_append, ihR b s hr]
        change run ρ (rightFirst l ++ [.add]) (b :: s) = _
        rw [run_append, ihL a (b :: s) hl]
        change run ρ [.add] (a :: b :: s) = _
        simp only [run, step, addMatrices_swap h]
        rfl
```
:::

그러므로 성공하는 예만으로 시험하면 이 결함은 보이지 않는다. 결함은 실패하는 입력에서 드러난다. [§2.6](chapter-02/index.html#right-first-evaluation)의 식 $`\mathrm{competing}=(x+y)+(T(x)+y)`을 $`ρ_A`($`x=A`, $`y=D`)에서 보자. 두 자식이 모두 실패하는 식이다. 정의는 2장의 것을 그대로 쓴다. 아래 첫 블록은 그 정의를 펼치면 위의 식이 됨을 `rfl`로 확인한다.

```lean
example : competing =
    .add (.add (.var "x") (.var "y")) (.add (.trans (.var "x")) (.var "y")) := rfl
```

```lean (name := competing)
example : rightFirst competing =
    [.load "y", .load "x", .transpose, .add, .load "y", .load "x", .add, .add] := rfl

#guard observeStack (run ρA (compile competing ++ [.add]) []) ==
  .error (.eval (.shapeMismatch (2, 3) (3, 1)))
#guard observeStack (run ρA (rightFirst competing ++ [.add]) []) ==
  .error (.eval (.shapeMismatch (3, 1) (3, 2)))
```

소스는 왼쪽 합 $`x+y`를 먼저 평가하고, $`A`(2×3)와 $`D`(3×1)의 모양이 달라 $`\mathrm{mismatch}(2×3,\,3×1)`로 실패한다. 오른쪽 합은 평가하지 않는다. `compile`의 코드도 $`\mathrm{load}\ x`, $`\mathrm{load}\ y`로 $`[D,A]`를 만든 뒤 첫 $`\mathrm{add}`에서 같은 오류로 실패한다. 정리 7.2가 말하는 그대로다.

`rightFirst`의 코드는 오른쪽 합부터, 그 안에서도 오른쪽 피연산자 $`y`부터 실행한다. $`\mathrm{load}\ y`로 $`[D]`, $`\mathrm{load}\ x`로 $`[A,D]`, $`\mathrm{transpose}`로 $`[τ(A),D]`가 된다. $`τ(A)=[[−2,1],[−1,2],[0,3]]`은 3×2다. 이어지는 $`\mathrm{add}`는 맨 위의 $`τ(A)`를 오른쪽, 그 아래 $`D`를 왼쪽으로 읽으므로 $`\mathrm{mismatch}(3×1,\,3×2)`로 실패한다. 소스가 약속한 오류와 다르다. 어느 합의 오류인지도, 그 합의 두 모양이 어느 순서로 적혔는지도 다르다. 이 식에는 덧셈이 셋 있다. 두 자식 $`x+y`와 $`T(x)+y`에 하나씩, 뿌리에 하나다. $`ρ_A`에서는 두 자식이 모두 실패하므로 뿌리의 덧셈은 어느 계산에서도 실행되지 않는다. 그래서 보고될 수 있는 오류는 어느 자식이 먼저 계산되어 실패하느냐(두 가지)와 그 합의 두 모양을 어느 순서로 적느냐(두 가지)의 조합, 네 가지다. 표로 모으면 다음과 같다.

:::table +header
*
  * 실패한 합
  * 왼쪽 피연산자의 모양을 앞에 (소스의 순서)
  * 오른쪽 피연산자의 모양을 앞에
*
  * 왼쪽 합 $`x+y`
  * $`\mathrm{mismatch}(2×3,\,3×1)`　← 소스, `compile`
  * $`\mathrm{mismatch}(3×1,\,2×3)`
*
  * 오른쪽 합 $`T(x)+y`
  * $`\mathrm{mismatch}(3×2,\,3×1)`
  * $`\mathrm{mismatch}(3×1,\,3×2)`　← `rightFirst`
:::

표의 두 축이 §7.3에서 짚은 두 순서다. 행은 어느 자식을 먼저 계산하는가, 곧 어느 합이 첫 오류가 되는가를 정한다. 열은 덧셈이 두 값 가운데 어느 쪽의 모양을 앞에 적는가를 정한다. 2장에서 본 오른쪽 우선 평가 `evalRight`와 나란히 놓으면 두 축이 따로 움직인다는 것이 보인다. 같은 입력 $`ρ_A`, 같은 식 $`\mathrm{competing}`에서 세 계산이 무엇을 어떤 순서로 하는지 따라가자.

_소스 평가와 `compile`._ 뿌리의 왼쪽 합 $`x+y`부터 계산한다. $`x`의 값 $`A`, $`y`의 값 $`D`를 차례로 얻고, 두 모양이 달라 왼쪽 피연산자 $`A`의 모양을 앞에 적은 $`\mathrm{mismatch}(2×3,\,3×1)`로 멈춘다. 오른쪽 합은 계산하지 않는다. 표의 왼쪽 위 칸이다.

_2장의 `evalRight`._ 모든 덧셈에서 오른쪽 피연산자를 먼저 평가하도록 순서만 바꾼 평가다. 뿌리에서 오른쪽 합 $`T(x)+y`로 먼저 들어가고, 그 안에서도 오른쪽 $`y`의 값 $`D`를 먼저, 이어서 $`T(x)`의 값 $`τ(A)`를 얻는다. 두 모양이 다르므로 실패하는데, 오류에 적는 순서는 소스와 같이 왼쪽 피연산자 $`τ(A)`가 앞이다. 결과는 $`\mathrm{mismatch}(3×2,\,3×1)`이고 뿌리의 왼쪽 합은 계산하지 않는다. 행만 바뀐 왼쪽 아래 칸이다.

_`rightFirst`._ 코드가 값을 계산하는 순서는 `evalRight`와 같다. $`\mathrm{load}\ y`로 $`[D]`, $`\mathrm{load}\ x`로 $`[A,D]`, $`\mathrm{transpose}`로 $`[τ(A),D]`가 되어, `evalRight`가 얻은 두 값이 같은 순서로 스택에 놓인다. 차이는 그다음 $`\mathrm{add}` 한 걸음에 있다. $`\mathrm{add}`는 아래의 $`D`를 왼쪽, 맨 위의 $`τ(A)`를 오른쪽으로 읽는다. 먼저 계산한 값이 아래에 깔리므로 소스의 왼쪽 피연산자 $`τ(A)`가 오른쪽 자리로 간 것이다. 결과는 $`\mathrm{mismatch}(3×1,\,3×2)`, 오른쪽 아래 칸이다.

정리하면 `evalRight`는 평가 순서 하나만 바꾼 변형이고, `rightFirst`는 그 위에 피연산자를 읽는 순서까지 바꾼 변형이다. 두 결함은 서로 독립적이다. 덧셈 하나만 있는 $`x+⟨B⟩`에서는 둘째 결함만 보인다. $`ρ_D`에서 소스와 `compile`은 $`\mathrm{mismatch}(3×1,\,2×3)`을, `rightFirst`는 $`\mathrm{mismatch}(2×3,\,3×1)`을 낸다. 두 잎이 모두 성공하므로 어느 자식을 먼저 계산하든 첫 오류가 생기는 덧셈은 같기 때문이다([C07-ORDER](chapter-07/index.html#C07-ORDER)). 거꾸로 이 책이 `evalRight`를 소스 의미론으로 택했다면, 번역에서 두 자식의 코드 순서만 바꾼 `rightFirst`로는 그 의미론도 지킬 수 없다. 오른쪽 코드를 먼저 실행하면 오른쪽 값이 아래에 깔리고 $`\mathrm{add}`는 아래 값을 왼쪽으로 읽으므로, 모양을 적는 순서까지 맞추려면 두 값을 맞바꾸는 명령 같은 장치가 더 필요하다.

정리 7.2의 증명 어디가 `rightFirst`에서 무너지는지 보자. 덧셈 경우에서 `rightFirst`의 코드는 $`G'(r)`을 $`s`에서 먼저 실행하므로, 오른쪽이 실패하면 왼쪽을 보지 않고 오른쪽의 오류를 낸다. 소스는 왼쪽이 실패하면 왼쪽의 오류를 내야 한다. 두 자식이 모두 실패하는 입력에서 증명의 “$`l`이 $`\mathrm{error}(d)`로 실패하면” 가지가 거짓이 된다. 두 자식이 모두 성공하는 입력에서는 스택이 $`a::b::s`가 되어 $`\mathrm{add}`가 $`b+a`를 계산한다. 값은 교환법칙으로 같지만 모양이 다를 때의 오류는 $`\mathrm{mismatch}(\mathrm{shape}\ b,\ \mathrm{shape}\ a)`이므로 마지막 가지도 거짓이 된다. 아래 정리는 정리 7.2의 진술을 `rightFirst`에 대해 쓰면 거짓임을 $`\mathrm{competing}`, $`ρ_A`, 빈 스택 하나로 보인다. 4장의 `not_equiv_of_observe`처럼 가정을 이 입력에 적용한 뒤 `observeStack`으로 바꾸고, 두 관찰이 다르다는 것을 `decide`가 계산으로 확인한다. `congrArg f h`는 등식 $`h:u=v`의 양변에 같은 함수 $`f`를 적용해 $`f(u)=f(v)`를 얻는다. `revert`는 가정을 목표의 전제로 되돌려 `decide`가 그 함의 전체를 계산하게 한다.

```lean (name := rightFirst_wrong)
theorem rightFirst_wrong :
    ¬ ∀ (ρ : Env) (e : Expr) (s : Stack),
        run ρ (rightFirst e) s =
          match eval ρ e with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d) := by
  intro h
  have same := congrArg observeStack (h ρA competing [])
  revert same
  decide
```

3장은 오른쪽부터 평가하는 규칙도 똑같이 결정적이라는 것을 보였다. 그러니 오른쪽부터 평가하는 언어도 얼마든지 정의할 수 있고, 그 언어에 맞는 번역도 있다. 이 장의 결론은 “왼쪽부터가 옳다”가 아니라 “번역의 순서는 소스 의미론이 약속한 순서를 따라야 한다”이다. 이 책의 소스는 2장에서 왼쪽부터 평가하고 왼쪽 모양을 앞에 적기로 약속했으므로, 번역도 왼쪽 자식의 코드를 먼저 내고 먼저 올라간 값을 왼쪽으로 읽어야 한다.

# 경계 사례
%%%
tag := "boundary-cases"
%%%

_Hitchhiker’s Guide_ 10.1절이 ‘기묘하지만 흥미로운’(bizarre but interesting) 삼중쌍 네 개로 정의를 시험했듯이, 정리 7.3이 극단에서 무엇을 말하는지 네 진술로 시험해 보자. 각 진술의 참·거짓을 먼저 종이에 예측하고 읽자. 첫째, 둘째, 넷째 진술에서는 $`s=[]`이다.

1. $`\mathrm{run}\ ρ_A\ (G(\mathrm{opt}(E))++[\mathrm{add}])\ []=\mathrm{error}(\mathrm{stackUnderflow}(2))`
1. $`\mathrm{run}\ ρ_D\ (G(\mathrm{opt}(E))++[\mathrm{add}])\ []=\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`
1. 모든 $`ρ`, $`s`, $`k`에 대해 $`\mathrm{run}\ ρ\ (G(E)++k)\ s=\mathrm{run}\ ρ\ (G(\mathrm{opt}(E))++k)\ s`
1. $`\mathrm{run}\ ρ_D\ ([\mathrm{transpose}]++(G(\mathrm{opt}(E))++[\mathrm{add}]))\ []=\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`

*1은 참이다.* 소스는 $`S`로 성공하므로 정리 7.3에 따라 후속 코드 $`[\mathrm{add}]`가 $`[S]`에서 시작하고, 값이 하나뿐이어서 $`\mathrm{stackUnderflow}(2)`로 실패한다. 실행 전체가 스택 부족으로 끝났지만 §7.3의 따름에 따라 생성 코드는 스택 부족을 내지 않는다. 그러므로 원인은 호출자의 코드에 있다. 정리 7.3 없이 실행 결과만 보면, 생성 코드의 $`\mathrm{add}`가 실패했는지 호출자의 $`\mathrm{add}`가 실패했는지 알 수 없다.

*2는 참이다.* 같은 후속 코드가 $`ρ_D`에서는 시작하지 않는다. 소스가 $`\mathrm{mismatch}(3×1,\,2×3)`으로 먼저 실패하기 때문이다. 후속 $`\mathrm{add}`가 실행되었다면 빈 스택 위의 값 하나로 진술 1과 같이 스택 부족을 냈겠지만, 그 실패는 일어나지 않는다. 소스의 오류가 호출자 코드의 오류를 가린다. 실행 결과에 나타나는 것은 언제나 _첫_ 오류다.

*3은 참이다.* 두 코드는 명령의 수가 다섯과 셋으로 다르고, 실행 도중의 스택도 다르다. §7.1의 표에서 $`G(E)`의 실행은 $`[τ(S),D]`를 한 번 더 거쳤다. 그러나 정리 7.3과, 그 셋째 줄을 뺀 최적화 없는 정리에 따라 양변은 모두 “$`\mathrm{eval}\ ρ\ E`가 $`\mathrm{ok}(m)`이면 $`\mathrm{run}\ ρ\ k\ (m::s)`, $`\mathrm{error}(d)`이면 $`\mathrm{error}(\mathrm{eval}(d))`”와 같다. 호출자는 어떤 스택과 어떤 후속 코드로도 두 코드를 구별할 수 없다. 이 장의 정리가 말하는 “같다”는 호출자에게 넘기는 것이 같다는 뜻이고, 중간 상태나 실행 시간이 같다는 뜻이 아니다. 4장의 $`≈`가 최종 결과만 비교한 것과 같은 한계다.

*4는 거짓이다.* 생성 코드 앞에 호출자의 준비 코드 $`[\mathrm{transpose}]`가 있다. 빈 스택에서 $`\mathrm{transpose}`는 $`\mathrm{stackUnderflow}(1)`로 실패하고, 따름정리 6.4에 따라 그 뒤의 명령은 하나도 실행되지 않는다. 소스의 오류는 나타날 기회가 없다. 정리 7.3은 실행이 생성 코드에서 _시작_할 때의 정리다. 앞에 준비 코드 $`p`가 있으면, 먼저 정리 6.3으로 $`p`를 잘라 내고 $`p`가 성공했다는 사실을 따로 알아야 정리 7.3을 쓸 수 있다. 준비 코드가 값 하나를 올리는 $`[\mathrm{push}\ B]`라면 $`p`가 성공하므로 같은 실행이 소스의 오류로 끝난다. 이 일반 진술은 과제 [C07-REJECT](chapter-07/index.html#C07-REJECT)의 `reject`다.

```lean (name := prepare)
#guard observeStack (run ρD ([.transpose] ++ (compile (opt bigE) ++ [.add])) []) ==
  .error (.stackUnderflow 1)
#guard observeStack (run ρD ([.push B] ++ (compile (opt bigE) ++ [.add])) []) ==
  .error (.eval (.shapeMismatch (3, 1) (2, 3)))
```

네 진술을 하나로 묶으면 이렇다. 정리 7.3은 실행 전체를 세 부분, 곧 호출자의 준비, 생성 코드, 호출자의 후속 코드로 나누고, 가운데 부분의 결과를 소스만으로 정한다. 앞부분이 실패하면 정리가 적용될 자리가 없다. 뒷부분의 실패는 정리가 대신 막아 주지 않는다. 그 대신 뒷부분이 어떤 스택을 받는지, 아예 받지 않는지를 정확히 말한다.

# 이 책이 증명하지 않은 것
%%%
tag := "not-proved"
%%%

이 책이 증명한 것은 작은 언어 하나의 번역 하나가 옳다는 사실이다. 실제 컴파일러와의 거리를 분명히 해 두자. 실제 JAX는 파이썬 함수를 추적해 jaxpr라는 중간 표현을 만든다. JAX는 jaxpr를 StableHLO로 낮추고, XLA 컴파일러가 그것을 여러 단계에 걸쳐 최적화해 장치별 코드로 컴파일한다. 단계마다 표현이 다르고, 단계마다 이 장의 정리 7.2에 해당하는 정리가 필요하다. 그 정리들을 이어 붙이는 일은 정리 7.3이 정리 5.3과 정리 7.2를 이은 방식을 여러 번 되풀이하는 것이지만, 단계 사이의 표현과 의미가 훨씬 복잡하다. 그런 컴파일러 전체를 증명한 대표적인 예가 C 컴파일러 CompCert다(Leroy, “Formal verification of a realistic compiler”, _Communications of the ACM_ 52(7), 2009). 이 장이 따른 Leroy의 강의는 그 증명의 첫 단계를 이 장과 같은 크기의 언어로 보여 준다.

범위 밖에 둔 것이 셋 더 있다. 첫째는 비용이다. 정리 7.3은 결과만 말하고 명령의 수, 실행 시간, 메모리 사용은 말하지 않는다. $`G(\mathrm{opt}(E))`가 $`G(E)`보다 명령이 둘 적은 것은 사실이지만, “최적화가 실행을 빠르게 한다”는 주장은 비용 모형을 정의해야 진술할 수 있다. 둘째는 수의 표현이다. 이 책의 행렬 원소는 정확한 정수이고 덧셈은 결합법칙과 교환법칙을 만족한다. 실제 가속기는 부동소수점을 쓰므로 계산 순서를 바꾸면 값이 달라질 수 있고, §7.5에서 성공하는 입력의 값이 같았던 근거부터 무너진다. 셋째는 기계의 모형이다. 이 장의 기계에는 레지스터도 메모리 주소도 없고, 스택은 길이 제한이 없다. 실제 기계로 내려가려면 그 각각을 모형에 넣고 번역의 정리를 다시 세워야 한다.

정리의 모양에 대해서도 한 가지 적어 둔다. 정리 7.2와 7.3은 함의가 아니라 등식이다. 그래서 생성 코드만 놓고 보면 정리 7.2가 두 방향의 결론을 모두 준다. 소스가 성공하면 코드도 성공한다는 것뿐 아니라, 생성 코드가 $`\mathrm{ok}(m::s)`로 끝났다면 소스가 $`m`으로 성공했다는 것도 따라 나온다. 오류 가지의 결과는 $`\mathrm{ok}`가 아니기 때문이다. 소스와 기계가 모두 결정적인 함수로 주어졌기에 가능한 진술이다. 비결정적인 언어나 끝나지 않는 실행이 있는 언어에서는 두 방향을 따로 증명해야 하며, 이를 위한 시뮬레이션 기법은 이 책의 범위를 넘는다. 앞에서 말한 Leroy의 강의와 CompCert 논문이 그 기법을 다룬다.

```lean
theorem compile_ok_source (ρ : Env) (e : Expr) (s : Stack) (m : Matrix)
    (h : run ρ (compile e) s = .ok (m :: s)) : eval ρ e = .ok m := by
  rw [compile_stack] at h
  cases he : eval ρ e with
  | error d => rw [he] at h; cases h
  | ok m' => rw [he] at h; cases h; rfl
```

거꾸로 읽기는 생성 코드의 경계에서 멈춘다. 후속 코드 $`k`가 실행되고 나면 마지막 스택은 $`k`의 결과이고, 소스의 값을 그대로 보여 주지 않을 수 있다. 아래 예에서 소스 $`⟨D⟩`는 3×1 행렬 $`D`로 성공하지만, 후속 코드 $`[\mathrm{transpose}]`를 지나면 스택에는 1×3 행렬 $`τ(D)`가 남는다. 정리 7.3은 소스의 결과에서 마지막 결과를 계산하는 법을 말할 뿐, 마지막 결과에서 소스의 결과를 되찾는 법을 말하지 않는다.

```lean
example : run ρA (compile (.lit D) ++ [.transpose]) [] = .ok [transpose D] := rfl

example : eval ρA (.lit D) = .ok D := rfl

example : transpose D ≠ D := fun h => by
  have rows := congrArg Matrix.rows h
  revert rows
  decide
```

이제 책의 첫머리에 던진 질문으로 돌아가자. 행렬을 계산하는 식을 고쳐 쓰고 스택 명령으로 옮겨도, 성공하면 같은 행렬을 다음 명령에 넘기고 실패하면 같은 첫 오류를 보고한다는 것을 어떻게 증명할까? 정리 7.3이 그 질문을 그대로 진술한 것이다. 질문의 각 구절이 정리의 각 부분에 대응한다.

:::table +header
*
  * 질문의 구절
  * 정리 7.3에서
  * 근거가 된 장
*
  * 식을 고쳐 쓰고
  * $`\mathrm{opt}(e)`, 그리고 셋째 줄의 $`\mathrm{eval}\ ρ\ (\mathrm{opt}(e))=\mathrm{eval}\ ρ\ e`
  * 5장 (정리 5.3, 그 밑의 1장 법칙 $`τ(τ(m))=m`)
*
  * 스택 명령으로 옮겨도
  * $`G(\cdot)`와 $`\mathrm{run}`, 둘째 줄의 정리 7.2
  * 6장의 기계, 이 장의 번역
*
  * 같은 행렬을 다음 명령에 넘기고
  * $`\mathrm{run}\ ρ\ k\ (m::s)`
  * 6장 정리 6.3 (첫 줄)
*
  * 같은 첫 오류를 보고한다
  * $`\mathrm{error}(\mathrm{eval}(d))`, $`d`는 소스의 첫 오류
  * 2장의 왼쪽 우선 평가
:::

증명은 1장의 좌표 하나에서 시작했다. $`(i,j)`가 $`(j,i)`를 거쳐 돌아온다는 사실이 행렬 법칙 $`τ(τ(m))=m`이 되었고, 4·5장에서 그 법칙이 보조정리 4.3을 거쳐 최적화 전체의 정리 5.3이 되었다. 2장은 덧셈이 실패할 때 어느 오류가 결과인지를 정했고, 그 약속이 이 장의 §7.5에서 번역의 순서를 정했다. 6장의 정리 6.3은 명령열을 자르는 칼이 되어 정리 7.2와 정리 7.3의 증명에 쓰였다. 마지막 정리는 새 귀납 없이 세 줄로 섰다. 앞의 장들이 각자 한 가지 일만 증명해 두었기 때문이다.

# 이 장에서 새로 소개한 Lean 구성 요소
%%%
tag := "constructs-compiler"
%%%

앞의 장에서 쓴 구성 요소(`induction … generalizing`, `cases … with`, `change`, `rw`, `simp only`, `decide`, `fail_if_success`, `#guard`, `#print axioms` 등)는 다시 설명하지 않는다.

:::table +header
*
  * 종류
  * 이름
  * 한 줄 설명
*
  * 전술
  * `calc`
  * 등식의 사슬을 줄마다 근거와 함께 적는다. `_`는 앞 줄의 오른쪽 식이다.
*
  * 전술
  * `t₁ <;> t₂`
  * `t₁`이 남긴 모든 목표에 `t₂`를 적용한다.
*
  * 전술
  * `revert h`
  * 가정 `h`를 목표의 전제로 되돌린다. 함의 전체를 `decide`로 계산할 때 쓴다.
*
  * 정의와 정리
  * `List.append_assoc`
  * `(p ++ q) ++ r = p ++ (q ++ r)`. 정리 6.3으로 자를 이음매를 앞으로 옮긴다.
*
  * 정의와 정리
  * `congrArg`
  * 등식 `u = v`에서 `f u = f v`를 얻는다.
*
  * 선언
  * 진술 안의 `match`
  * 결론을 계산된 값의 생성자에 따라 가른다. 진술마다 보조 함수가 생기므로 다른 파일에서는 `rw` 뒤에 `rfl`이 필요할 수 있다.
:::

§7.4와 §7.5의 접기에 실은 증명은 본문에서 쓰지 않는 전술 몇 가지를 쓴다. `by_cases`(명제가 참인 경우와 거짓인 경우로 나눔), `subst`(변수에 대한 등식 가정으로 그 변수를 없앰), `congr`(양변이 같은 생성자이면 인자끼리의 등식으로 줄임), `funext`(두 함수가 모든 인자에서 같음을 보여 함수의 등식을 얻음)다.

마지막으로 이 장의 중심 결과가 기대는 공리를 확인한다. 세 줄은 정리 7.2, 그 따름, 정리 7.3에 해당한다.

```lean (name := axioms)
#print axioms compile_stack
#print axioms compile_no_underflow
#print axioms optimized_after
```

```leanOutput axioms
'Chapter07.compile_stack' depends on axioms: [propext]
```

```leanOutput axioms
'Chapter07.compile_no_underflow' depends on axioms: [propext]
```

```leanOutput axioms
'Chapter07.optimized_after' depends on axioms: [propext]
```

세 정리 모두 `propext`에만 기댄다고 보고된다. Lean 코어의 표준 공리이며, 5장의 `opt_equiv`가 기대는 것과 같다. 이 장은 새 공리를 하나도 더하지 않았다.

이 장의 실습은 [연습](chapter-07/index.html#ch07-exercises)과 [과제](chapter-07/index.html#ch07-homework) 절에 있다.

# 연습
%%%
tag := "ch07-exercises"
number := false
%%%

실습 파일을 준비하고 검사기를 실행하는 방법은 [1장 연습](chapter-01/index.html#ch01-exercises) 머리의 안내와 같다. 관찰 값을 채우기 전에 스택을 종이에 먼저 그려 보자.

## C07-PREDICT · 세 저장 스택
%%%
tag := "C07-PREDICT"
%%%

호출자는 $`x=A`인 환경에서 접은 $`E`의 코드 뒤에 $`\mathrm{add}`를 붙인다. 생성 코드가 끝나면 스택 맨 위에 $`S`가 놓이고, 그 아래는 호출자가 저장해 둔 스택이다. 세 저장 스택 $`[A]`, $`[]`, $`[D]`에서 최종 관찰을 종이로 먼저 예측한 뒤 `savedA`, `savedNone`, `savedD`에 채운다. 어느 경우든 생성 코드는 성공한다(정리 7.2). 실패가 있다면 그것은 후속 $`\mathrm{add}`의 것이다.

이어서 `predict_same`의 오른쪽은 $`x=D`, 빈 저장 스택에서 같은 코드를 실행한 것이다. 두 실행이 같은 관찰을 낸다는 것을 확인하고, 각 오류를 낸 명령이 생성 코드의 $`\mathrm{add}`인지 후속 코드의 $`\mathrm{add}`인지 종이에 적는다.

```
cp -n exercises/07/C07-PREDICT.lean MyC07Predict.lean
python3 check_exercise.py C07-PREDICT MyC07Predict.lean
```

[풀이](chapter-07/index.html#sol-C07-PREDICT)

:::disclosure
힌트 · 후속 `add`가 읽는 두 값

세 경우 모두 생성 코드가 끝난 스택은 $`S`가 저장 스택 위에 놓인 것이다. 후속 $`\mathrm{add}`는 맨 위의 $`S`를 오른쪽, 그 아래 값을 왼쪽으로 읽는다. 값을 채운 뒤에는 `decide`가 각 등식을 계산으로 확인한다.
:::

## C07-RESUME · 후속 코드를 잃은 구현
%%%
tag := "C07-RESUME"
%%%

`buggy`는 접은 식의 코드 뒤에 전치를 붙이지만 호출자가 준 `k`를 버린다. 먼저 $`e=⟨D⟩`, $`s=[]`, $`k=[\mathrm{add}]`에서 `buggy`의 실제 결과(`buggyResult`)와 $`k`까지 실행했을 때의 기대 결과(`expectedResult`)를 채운다. 다음으로 명령열의 구조가 다르다는 것을 등식의 부정 `buggy_code_differs`로 보인다. 마지막으로 `program`을 고치고, 명령열의 구조 등식 `program_code`와 실행의 등식 `resume`을 증명한다.

```
cp -n exercises/07/C07-RESUME.lean MyC07Resume.lean
python3 check_exercise.py C07-RESUME MyC07Resume.lean
```

[풀이](chapter-07/index.html#sol-C07-RESUME)

:::disclosure
힌트 1 · $`k`가 들어갈 자리

`program_code`의 우변을 읽자. 전치 명령 뒤에 $`k` 전체가 와야 한다.
:::

:::disclosure
힌트 2 · 정리 7.3 쓰기

`program`을 펼친 뒤 정리 7.3(`optimized_after`)을 후속 코드 `.transpose :: k`에 쓰고, 가정 `h`로 `match`의 대상을 바꾼다. 남는 것은 한 걸음 실행이다.
:::

## C07-RIGHT · 오른쪽 코드의 시작
%%%
tag := "C07-RIGHT"
%%%

§7.2의 $`\mathrm{nested}=⟨B⟩+(x+⟨B⟩)`를 시작 스택 $`[D]`, $`x=A`에서 실행한다. 오른쪽 피연산자의 코드가 시작하기 직전의 스택을 `beforeRight`에, 최종 스택을 `finalNested`에 채운다. 이어서 임의의 시작 스택에서 생성 코드가 그 스택 위에 값 하나만 올린다는 것(`nested_pushes_one`)을 정리 7.2로 보인다.

```
cp -n exercises/07/C07-RIGHT.lean MyC07Right.lean
python3 check_exercise.py C07-RIGHT MyC07Right.lean
```

[풀이](chapter-07/index.html#sol-C07-RIGHT)

:::disclosure
힌트 · 정리 7.2를 쓰는 법

`rw [compile_stack]` 뒤에 `eval ρA nested`가 계산되면 `match`가 성공 가지로 줄어든다. 그 값이 존재의 증거다.
:::

## C07-ORDER · 덧셈 하나에서 본 `rightFirst`
%%%
tag := "C07-ORDER"
%%%

$`x+⟨B⟩`에는 덧셈이 하나뿐이다. $`x=D`에서 두 생성기의 결과를 `leftFirstError`와 `rightFirstError`에 채우고, 둘의 차이가 §7.5의 두 변화(먼저 번역하는 자식, 스택에서 읽는 피연산자의 순서) 가운데 어느 것에서 오는지 종이에 적는다.

```
cp -n exercises/07/C07-ORDER.lean MyC07Order.lean
python3 check_exercise.py C07-ORDER MyC07Order.lean
```

[풀이](chapter-07/index.html#sol-C07-ORDER)

:::disclosure
힌트 · 두 잎은 모두 성공한다

$`ρ_D`에서 $`x`와 $`⟨B⟩`는 모두 값을 낸다. 그렇다면 어느 자식을 먼저 번역하느냐가 첫 오류를 바꿀 수 있을까? 두 코드에서 $`\mathrm{add}` 직전의 스택을 그려 보자.
:::

## C07-PLAIN · 최적화 없는 정리 7.3
%%%
tag := "C07-PLAIN"
%%%

정리 7.3의 `calc`에서 5장의 동치를 쓰는 셋째 줄을 빼면 최적화하지 않은 코드에 대한 같은 정리를 얻는다. 정리 6.3과 정리 7.2만으로 `calc`를 써서 `compile_after`를 증명한다.

```
cp -n exercises/07/C07-PLAIN.lean MyC07Plain.lean
python3 check_exercise.py C07-PLAIN MyC07Plain.lean
```

[풀이](chapter-07/index.html#sol-C07-PLAIN)

:::disclosure
힌트 · 화면에는 같아 보이는 양변

§7.4의 `calc`를 그대로 따라 쓰되 `opt`를 지운다. 둘째 줄에서 `rw [compile_stack]` 뒤에 양변이 똑같아 보이는데도 목표가 남으면 §7.4 끝의 `match` 보조 함수 이야기를 다시 읽자.
:::

# 과제
%%%
tag := "ch07-homework"
number := false
%%%

호출자의 코드와 언어를 넓히는 과제다.

## C07-REJECT · 준비 코드 뒤의 소스 오류
%%%
tag := "C07-REJECT"
%%%

호출자가 준비 코드 `setup`, 접은 식의 코드, 후속 코드 `k`를 차례로 놓는다. `setup`이 성공해 스택 `prepared`를 남겼다는 가정(`ready`) 아래에서, 소스가 실패하면 전체 실행이 그 소스 오류를 낸다는 것을 증명한다. 먼저 `reject`를 증명한다. 첫 목표에 곧바로 `rw [optimized_after]`를 쓰면 실패한다. 지금 `run`이 맨 먼저 실행하는 코드가 무엇인지 보고, 정리 6.3과 정리 7.3이 각각 어디에 필요한지 표시하라. 이어서 `ready`를 빼면 같은 결론이 거짓임을 $`x=D`, 준비 코드 $`[\mathrm{transpose}]`, 빈 시작 스택으로 보인다(`ready_needed`).

```
cp -n exercises/07/C07-REJECT.lean MyC07Reject.lean
python3 check_exercise.py C07-REJECT MyC07Reject.lean
```

[풀이](chapter-07/index.html#sol-C07-REJECT)

:::disclosure
힌트 1 · 준비 코드부터 자르기

정리 6.3(`run_append`)으로 `setup`과 나머지를 자르고, `ready`로 `setup`의 결과를 대입한다. 남는 실행은 `prepared`에서 시작한다.
:::

:::disclosure
힌트 2 · 거짓임을 계산으로

§7.5의 `rightFirst_wrong`처럼 가정을 한 입력에 적용하고, `congrArg observeStack`으로 관찰을 비교한 뒤 `revert`와 `decide`로 계산한다.
:::

## C07-SCALE · 스칼라곱의 번역
%%%
tag := "C07-SCALE"
%%%

정수 배율 $`a`를 가진 $`a·e`를 소스와 기계에 더한 확장이다. 이어 푸는 독자를 위한 과제다. 확장 소스 `SExpr`와 `seval`은 2장, 순회 `sopt`는 5장, 확장 명령 `ScaleInstr`와 `stepScale`, `runScale`은 6장의 것을 쓴다. 정리 6.3의 확장(6장 과제 [C06-APPEND](chapter-06/index.html#C06-APPEND))과 `sopt`가 값을 보존한다는 사실(5장 과제 [C05-SCALE](chapter-05/index.html#C05-SCALE)의 `swalk_value`에 `scancel`의 국소 법칙을 더해 얻는다)은 앞 장 과제의 결과이므로, 시작 파일은 그 둘을 명제 `ScaleAppend`와 `SoptPreserves`로 적고 가정으로 받는다. 장 끝의 풀이는 두 명제도 증명하므로, 확장한 정리는 결국 가정 없이 성립한다. 이 장이 소유하는 것은 번역의 새 절 $`G(a·e)=G(e)++[\mathrm{scale}\ a]`와 정리 7.2·7.3의 새 가지다.

먼저 `scompile`의 새 절을 채운다. 나머지 네 절은 정의 7.1과 같고, 기존 명령은 `base`로 감싼다. 다음으로 정리 7.2의 새 가지를 증명한다. 다른 가지는 본문의 증명과 같다. 새 가지에서는 자식이 실패할 때와 성공할 때를 나눈다. 자식이 성공하면 $`\mathrm{scale}\ a`는 스택이 비어 있지 않은 규칙으로만 실행된다는 것을 확인하라. 이어서 정리 7.3의 확장 `soptimized_after`를 새 귀납 없이 얻는다. 본문의 `calc` 세 줄을 따라가되, 각 줄이 어느 정리를 쓰는지 적어라. 마지막으로 배율 0을 본다. $`x=D`에서 $`0·(x+⟨B⟩)`의 코드는 영행렬을 내지 않는다. 확장 기계도 같은 스택과 오류를 쓰므로 본문의 `observeStack`으로 결과를 읽는다. 결과를 `zeroOnD`에 채우고, 3장 과제의 “무조건 영행렬로 돌려주는 계산”과 어느 규칙에서 어긋나는지 한 문장으로 적는다.

```
cp -n exercises/07/C07-SCALE.lean MyC07Scale.lean
python3 check_exercise.py C07-SCALE MyC07Scale.lean
```

[풀이](chapter-07/index.html#sol-C07-SCALE)

:::disclosure
힌트 1 · 새 가지는 전치 가지와 같은 모양

$`G(a·e)`도 자식의 코드 뒤에 명령 하나를 붙인다. 전치 가지처럼 `append`로 자르고, 자식의 귀납가정을 같은 스택 `s`에 쓴 뒤 `seval ρ c`의 결과로 나눈다.
:::

:::disclosure
힌트 2 · 가정으로 받은 정리 쓰기

`append`와 `preserve`는 등식을 주는 가정이므로 `rw [append]`, `rw [preserve]`처럼 정리 이름 자리에 쓴다. 둘째 줄의 `rw [scompile_stack append]`는 같은 파일의 `match`를 쓰므로 그것만으로 닫힌다.
:::

# 풀이
%%%
tag := "ch07-solutions"
number := false
%%%

## C07-PREDICT
%%%
tag := "sol-C07-PREDICT"
%%%

저장 스택 $`[A]`에서 후속 $`\mathrm{add}`는 아래의 $`A`를 왼쪽, 위의 $`S`를 오른쪽으로 더해 $`A+S`를 남긴다. 첫 행은 $`−2−1`, $`−1+0`, $`0+1`이므로 $`A+S=[[−3,−1,1],[3,5,7]]`이다. 빈 저장 스택에서는 $`S` 하나뿐이라 $`\mathrm{add}`가 두 값을 꺼내지 못한다. 저장 스택 $`[D]`에서는 왼쪽 $`D`(3×1)와 오른쪽 $`S`(2×3)의 모양이 다르다. `predict_same`의 두 오류는 관찰이 같지만 낸 명령이 다르다. 왼쪽의 오류는 후속 $`\mathrm{add}`가 낸다. 생성 코드의 $`\mathrm{add}`는 $`A`와 $`B`를 더해 성공했다. 오른쪽은 생성 코드의 $`\mathrm{add}`가 $`D`와 $`B`를 더하다 실패하고, 후속 $`\mathrm{add}`는 실행되지 않는다. 관찰 값만으로는 어느 명령의 오류인지 알 수 없다. 정리 7.3은 실행을 두 부분으로 나눠 이를 구별한다.

```lean -keep
def trial (s : Stack) : Observation :=
  observeStack (run ρA (compile (opt bigE) ++ [.add]) s)

def savedA : Observation := .ok [((2, 3), [[-3, -1, 1], [3, 5, 7]])]

def savedNone : Observation := .error (.stackUnderflow 2)

def savedD : Observation := .error (.eval (.shapeMismatch (3, 1) (2, 3)))

theorem predict_savedA : trial [A] = savedA := by decide

theorem predict_savedNone : trial [] = savedNone := by decide

theorem predict_savedD : trial [D] = savedD := by decide

theorem predict_same :
    trial [D] = observeStack (run ρD (compile (opt bigE) ++ [.add]) []) := by decide
```

## C07-RESUME
%%%
tag := "sol-C07-RESUME"
%%%

`buggy`는 $`D`를 올려 전치한 $`τ(D)`(1×3) 하나를 남기고 끝난다. $`k`까지 실행하면 $`\mathrm{add}`가 $`τ(D)` 하나 위에서 실행되어 $`\mathrm{stackUnderflow}(2)`로 실패한다. 두 명령열은 $`[\mathrm{push}\ D,\ \mathrm{transpose}]`와 $`[\mathrm{push}\ D,\ \mathrm{transpose},\ \mathrm{add}]`이고 셋째 칸에서 갈린다. `resume`은 정리 7.3을 후속 코드 `.transpose :: k`에 쓰고, 소스가 $`m`으로 성공한다는 가정을 대입한다. 남는 `run ρ (.transpose :: k) (m :: s)`는 한 걸음 실행이므로 정의대로 계산된다.

```lean -keep
def buggy (e : Expr) (_k : List Instr) : List Instr :=
  compile (opt e) ++ [.transpose]

def buggyResult : Observation := .ok [((1, 3), [[2, 1, 0]])]

def expectedResult : Observation := .error (.stackUnderflow 2)

theorem buggy_result :
    observeStack (run ρA (buggy (.lit D) [.add]) []) = buggyResult := by decide

theorem expected_result :
    observeStack (run ρA (compile (opt (.lit D)) ++ (.transpose :: [.add])) []) =
      expectedResult := by decide

theorem buggy_code_differs :
    buggy (.lit D) [.add] ≠ compile (opt (.lit D)) ++ (.transpose :: [.add]) := by
  intro h
  cases h

def program (e : Expr) (k : List Instr) : List Instr :=
  compile (opt e) ++ (.transpose :: k)

theorem program_code (e : Expr) (k : List Instr) :
    program e k = compile (opt e) ++ ([.transpose] ++ k) := by
  rfl

theorem resume (ρ : Env) (e : Expr) (m : Matrix) (h : eval ρ e = .ok m)
    (s : Stack) (k : List Instr) :
    run ρ (program e k) s = run ρ k (transpose m :: s) := by
  rw [program, optimized_after, h]
  rfl
```

## C07-RIGHT
%%%
tag := "sol-C07-RIGHT"
%%%

오른쪽 코드가 시작하기 직전에는 $`\mathrm{push}\ B`가 한 번 실행되어 스택이 $`[B,D]`다. 최종 스택에서는 바깥 $`\mathrm{add}`가 $`B+S=[[0,1,2],[3,4,5]]`를 $`D` 위에 놓는다. `nested_pushes_one`에서는 `eval ρA nested`가 성공하므로 정리 7.2의 첫 가지가 $`m::s`를 준다.

```lean -keep
def beforeRight : Observation :=
  .ok [((2, 3), [[1, 1, 1], [1, 1, 1]]), ((3, 1), [[2], [1], [0]])]

def finalNested : Observation :=
  .ok [((2, 3), [[0, 1, 2], [3, 4, 5]]), ((3, 1), [[2], [1], [0]])]

theorem right_start : observeStack (run ρA [.push B] [D]) = beforeRight := by decide

theorem nested_final : observeStack (run ρA (compile nested) [D]) = finalNested := by
  decide

theorem nested_pushes_one (s : Stack) :
    ∃ m, run ρA (compile nested) s = .ok (m :: s) := by
  rw [compile_stack]
  exact ⟨_, rfl⟩
```

## C07-ORDER
%%%
tag := "sol-C07-ORDER"
%%%

두 잎은 모두 성공하므로 어느 자식을 먼저 번역하느냐는 이 식에서 결과를 바꾸지 않는다. 차이는 $`\mathrm{add}`가 아래 값을 왼쪽으로 읽는 데서 온다. `compile`은 $`D`를 먼저 올려 소스와 같은 $`\mathrm{mismatch}(3×1,\,2×3)`을 내고, `rightFirst`는 $`B`를 먼저 올려 $`B`가 왼쪽이 되므로 $`\mathrm{mismatch}(2×3,\,3×1)`을 낸다.

```lean -keep
def leftFirstError : Observation := .error (.eval (.shapeMismatch (3, 1) (2, 3)))

def rightFirstError : Observation := .error (.eval (.shapeMismatch (2, 3) (3, 1)))

theorem compile_order :
    observeStack (run ρD (compile sumExpr) []) = leftFirstError := by decide

theorem rightFirst_order :
    observeStack (run ρD (rightFirst sumExpr) []) = rightFirstError := by decide
```

## C07-PLAIN
%%%
tag := "sol-C07-PLAIN"
%%%

`calc`의 첫 줄은 정리 6.3, 둘째 줄은 정리 7.2다. 셋째 줄은 소스의 결과로 나눠 $`>>=`를 계산한다. 학습자 파일은 정리 7.2와 다른 파일이므로 둘째 줄의 두 `match`가 서로 다른 보조 함수가 되고, `rw [compile_stack]` 뒤에 `rfl`이 한 번 더 필요하다. 이 책의 장처럼 같은 파일에서는 `rw`만으로 목표가 닫히고 남은 목표가 없으므로 `rfl`을 따로 쓰면 오류가 난다. 아래 풀이의 `<;> rfl`은 `rw`가 남긴 목표에만 `rfl`을 쓰므로 두 경우에 모두 맞는다.

```lean -keep
theorem compile_after (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile e ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error d => .error (.eval d) := by
  calc run ρ (compile e ++ k) s
      = (run ρ (compile e) s >>= run ρ k) := run_append ρ _ k s
    _ = ((match eval ρ e with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d)) >>= run ρ k) := by rw [compile_stack] <;> rfl
    _ = _ := by cases eval ρ e <;> rfl
```

## C07-REJECT
%%%
tag := "sol-C07-REJECT"
%%%

맨 먼저 실행하는 코드는 `setup`이다. 정리 6.3으로 `setup`과 나머지를 자르고, `ready`로 `setup`의 결과를 대입한다. 남는 실행은 `prepared`에서 시작하는 `compile (opt e) ++ k`이고, 정리 7.3과 `h`가 소스 오류를 준다. `ready_needed`에서 $`E`는 $`ρ_D`에서 $`\mathrm{mismatch}(3×1,\,2×3)`로 실패하지만, 준비 코드 $`\mathrm{transpose}`가 빈 스택에서 먼저 실패한다.

```lean -keep
theorem reject (ρ : Env) (e : Expr) (d : EvalError) (h : eval ρ e = .error d)
    (s prepared : Stack) (setup k : List Instr)
    (ready : run ρ setup s = .ok prepared) :
    run ρ (setup ++ (compile (opt e) ++ k)) s = .error (.eval d) := by
  rw [run_append, ready]
  change run ρ (compile (opt e) ++ k) prepared = _
  rw [optimized_after, h]

theorem ready_needed :
    ¬ ∀ (ρ : Env) (e : Expr) (d : EvalError) (s : Stack) (setup k : List Instr),
        eval ρ e = .error d →
          run ρ (setup ++ (compile (opt e) ++ k)) s = .error (.eval d) := by
  intro h
  have claim := h ρD bigE (.shapeMismatch (3, 1) (2, 3)) [] [.transpose] [.add] rfl
  have seen := congrArg observeStack claim
  revert seen
  decide
```

## C07-SCALE
%%%
tag := "sol-C07-SCALE"
%%%

새 절은 자식의 코드가 값을 올린 뒤 그 값 하나에 배율을 곱한다. 정리 7.2의 새 가지는 `append`로 자식 코드와 $`[\mathrm{scale}\ a]`를 자르고, 자식의 귀납가정을 같은 스택 $`s`에 쓴다. 자식이 실패하면 $`>>=`가 오류를 그대로 넘긴다. 성공하면 $`m::s` 위에서 $`\mathrm{scale}\ a`가 한 걸음 실행된다. 정리 7.3의 확장은 첫 줄이 정리 6.3의 확장(`append`), 둘째 줄이 정리 7.2의 확장(`scompile_stack`), 셋째 줄이 `sopt`의 보존(`preserve`)을 쓴다. 배율 0의 코드는 자식의 덧셈이 먼저 실패해 $`\mathrm{mismatch}(3×1,\,2×3)`을 낸다. $`\mathrm{scale}\ 0`은 자식 코드가 성공해 값을 올린 뒤에만 실행되기 때문이다. 무조건 영행렬을 내는 계산은 3장의 스칼라곱 오류 규칙(자식의 오류를 전달)과 어긋난다. 마지막 세 정리가 두 가정을 채운다. `scale_append_holds`는 [C06-APPEND](chapter-06/index.html#C06-APPEND)의 귀납을 되풀이하고, `sopt_preserves`는 `scancel`의 국소 법칙을 먼저 증명한 뒤 [C05-SCALE](chapter-05/index.html#C05-SCALE)의 `swalk_value`처럼 구조적 귀납으로 보존을 증명한다. 두 정리가 있으면 `soptimized_after_closed`가 가정 없이 성립한다.

```lean -keep
def ScaleAppend : Prop :=
  ∀ (ρ : Env) (first second : List ScaleInstr) (stack : Stack),
    runScale ρ (first ++ second) stack = (runScale ρ first stack >>= runScale ρ second)

def SoptPreserves : Prop :=
  ∀ (ρ : Env) (e : SExpr), seval ρ (sopt e) = seval ρ e

def scompile : SExpr → List ScaleInstr
  | .lit m => [.base (.push m)]
  | .var x => [.base (.load x)]
  | .trans e => scompile e ++ [.base .transpose]
  | .add l r => scompile l ++ scompile r ++ [.base .add]
  | .scale a e => scompile e ++ [.scale a]

theorem scompile_stack (append : ScaleAppend) (ρ : Env) (e : SExpr) (s : Stack) :
    runScale ρ (scompile e) s =
      match seval ρ e with
      | .ok m => .ok (m :: s)
      | .error d => .error (.eval d) := by
  induction e generalizing s with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    rw [scompile, append, ih]
    simp only [seval]
    cases seval ρ c <;> rfl
  | add l r ihL ihR =>
    rw [scompile, List.append_assoc, append, ihL]
    simp only [seval]
    cases seval ρ l with
    | error d => rfl
    | ok a =>
      change runScale ρ (scompile r ++ [.base .add]) (a :: s) = _
      rw [append, ihR]
      cases seval ρ r with
      | error d => rfl
      | ok b =>
        change runScale ρ [.base .add] (b :: a :: s) =
          match addMatrices a b with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d)
        simp only [runScale, stepScale, step]
        cases addMatrices a b <;> rfl
  | scale a c ih =>
    rw [scompile, append, ih]
    simp only [seval]
    cases seval ρ c <;> rfl

theorem soptimized_after (append : ScaleAppend) (preserve : SoptPreserves)
    (ρ : Env) (e : SExpr) (s : Stack) (k : List ScaleInstr) :
    runScale ρ (scompile (sopt e) ++ k) s =
      match seval ρ e with
      | .ok m => runScale ρ k (m :: s)
      | .error d => .error (.eval d) := by
  calc runScale ρ (scompile (sopt e) ++ k) s
      = (runScale ρ (scompile (sopt e)) s >>= runScale ρ k) := append ρ _ k s
    _ = ((match seval ρ (sopt e) with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d)) >>= runScale ρ k) := by
        rw [scompile_stack append]
    _ = _ := by
        rw [preserve]
        cases seval ρ e <;> rfl

def zeroScaled : SExpr := .scale 0 (.add (.var "x") (.lit B))

def zeroOnD : Observation := .error (.eval (.shapeMismatch (3, 1) (2, 3)))

theorem zeroScaled_onD :
    observeStack (runScale ρD (scompile zeroScaled) []) = zeroOnD := by
  decide

theorem zeroScaled_onA :
    observeStack (runScale ρA (scompile zeroScaled) []) =
      .ok [((2, 3), [[0, 0, 0], [0, 0, 0]])] := by
  decide

theorem scale_append_holds : ScaleAppend := by
  intro ρ first second stack
  induction first generalizing stack with
  | nil => rfl
  | cons instr code ih =>
    simp only [List.cons_append, runScale]
    cases stepScale ρ instr stack with
    | error reason => rfl
    | ok next => exact ih next

theorem sopt_preserves : SoptPreserves := by
  intro ρ e
  have law :
      ∀ c, seval ρ (Chapter05.scancel c) = (seval ρ c).map Chapter01.transpose := by
    intro c
    cases c with
    | trans d =>
      change seval ρ d = ((seval ρ d).map Chapter01.transpose).map Chapter01.transpose
      cases seval ρ d with
      | error δ => rfl
      | ok m =>
        change Except.ok m = Except.ok (Chapter01.transpose (Chapter01.transpose m))
        rw [Chapter01.transpose_twice]
    | lit m => rfl
    | var x => rfl
    | add l r => rfl
    | scale a e => rfl
  induction e with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    change seval ρ (Chapter05.scancel (Chapter05.swalk Chapter05.scancel c)) =
      (seval ρ c).map Chapter01.transpose
    rw [law]
    change (seval ρ (sopt c)).map Chapter01.transpose = _
    rw [ih]
  | add l r ihL ihR =>
    change seval ρ (.add (sopt l) (sopt r)) = _
    simp only [seval]
    rw [ihL, ihR]
  | scale a c ih =>
    change (seval ρ (sopt c)).map (Chapter01.scaleMatrix a) = _
    rw [ih]
    rfl

theorem soptimized_after_closed (ρ : Env) (e : SExpr) (s : Stack) (k : List ScaleInstr) :
    runScale ρ (scompile (sopt e) ++ k) s =
      match seval ρ e with
      | .ok m => runScale ρ k (m :: s)
      | .error d => .error (.eval d) :=
  soptimized_after scale_append_holds sopt_preserves ρ e s k
```

```lean -show
end Chapter07
```
