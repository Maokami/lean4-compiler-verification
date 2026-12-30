-- English SHA-256: 912311a29392458ccba4866b4bff01011a54a0794711291a0c22f679f1e952ba
-- Terminology SHA-256: 19986639eefbf1fb9771d4908c836f9a88389b227b385f655f7d5a1396a51e79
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
*이 장에서.* 식을 기계의 명령으로 옮기는 번역을 정의한다. 그 코드가 어떤 시작 스택에서든 식의 값을 올리거나 첫 오류로 멈춤을 증명하고, 이를 최적화기와 뒤따르는 코드에 결합한다.

*선수 지식.* 2장, 5장, 6장.

*이어지는 내용.* 8장은 실행 전에 식의 모양을 검사하고, 검사를 통과한 식의 생성 코드가 실패할 수 없음을 보인다.
:::

*Lean 4* · [이 장의 Lean 파일](lean/Ch07.html) · [전체 Lean 소스](lean/index.html) · 모듈 `Chapter07` · 실습·과제 7문항 (`C07-PREDICT`–`C07-LENGTH`)

:::keyTerms
용어 :: 기호 / Lean :: 뜻 :: 첫 등장
코드 생성 :: $`G(e)`, `compile` :: 식 나무 `Expr`을 후위 순서의 `List Instr` 명령열로 옮기는 번역 함수 :: §7.1
시작 스택 불변식 :: `compile_stack` :: *모든* 시작 스택 `s`에서 `G(e)`가 `ok (m :: s)` 또는 `error (eval d)`를 내는 정확성 :: §7.2–7.3
스택 부족 부재 :: `compile_no_underflow` :: 생성 코드는 절대 `VMError.stackUnderflow n` 오류로 끝나지 않음 :: §7.3
후속 코드 :: $`k : \mathrm{List}\ \mathrm{Instr}` :: `optimized_after`에서 `G(opt e)` 뒤에 이어 실행되는 호출자 명령열 :: §7.4
:::

컴파일러는 자기 코드를 더 큰 프로그램에 넘긴다. 호출자가 저장한 값이 이미 스택에 있고, 코드가 끝나면 호출자 자신의 명령이 실행된다. 6장은 $`x+⟨B⟩`의 코드를 손으로 써서 이런 상황에서 실행했다. 컴파일러는 그런 코드를 모든 식에 대해 써야 한다.

*생성 코드는 뒤에 어떤 코드가 와도 소스의 약속을 지키는가?*

2장의 평가기가 이상화된 인터프리터이고 6장의 기계가 이상화된 프로세서라면, 이 장의 번역은 이상화된 컴파일러다. 번역은 값을 계산하지 않고 명령을 쓸 뿐이므로, 그 정확성은 명령의 실행에 관한 정리다. *코드 생성*을 정의하고(정의 7.1), 생성 코드가 어떤 시작 스택에서든 식의 값을 올리거나 첫 오류로 멈춤을 증명한다(정리 7.2). 이를 정리 5.3, 6.3과 결합하면 어떤 코드가 뒤따라도 된다(정리 7.4).

:::figureDiagram "ch07-compile-contract"
빈 스택 귀납이 `add`에서 막히는 이유, `compile_stack`이 임의 시작 스택 `s`를 보존하는 원리, 후속 코드 `k` 앞의 `optimized_after`, 그리고 `competing`에서 드러나는 오른쪽 우선 반례.
:::

:::table +header
*
  * 비교 기준
  * 순진한 빈 스택 진술 (`s = []`)
  * 임의 시작 스택 불변식 (`∀ s`, `compile_stack`)
*
  * 성공 시 진술
  * `run ρ (compile e) [] = .ok [m]`
  * `∀ s, run ρ (compile e) s = .ok (m :: s)`
*
  * `l + r`의 왼쪽 코드 `G(l)`
  * `[]`에서 시작해 `[a]`를 남김
  * `s`에서 시작해 `a :: s`를 남김
*
  * `l + r`의 오른쪽 코드 `G(r)`
  * *증명 막힘!* `[a]` 위의 실행이 필요하나 `s = []` 귀납가정은 답을 주지 못함
  * 귀납가정 `ihR`에 `s' := a :: s`를 대입해 `b :: a :: s`에 도달
*
  * 호출자 안전성 및 결합
  * 스택에 이미 값이 놓인 호출 문맥에 대해 아무 보장을 못 함
  * 시작 스택 `s` 보존을 보증하고 임의의 후속 코드 `++ k`와 즉시 결합
:::

이 장이 쓰는 앞 장의 결과는 다음과 같다.

:::table +header
*
  * 번호
  * 진술
  * Lean 이름
*
  * 정의 2.1과 2.4
  * `eval ρ e`는 $`\mathrm{ok}(m)`이거나 첫 오류 $`\mathrm{error}(d)`다. 덧셈은 왼쪽 피연산자를 먼저 평가하고, $`\mathrm{mismatch}(p,q)`는 왼쪽 모양 $`p`를 먼저 적는다.
  * `addMatrices`, `eval`
*
  * §2.6.2와 §2.6.3
  * 식 `competing`은 두 자식이 서로 다른 오류로 실패한다. `evalRight`는 모든 덧셈에서 오른쪽 피연산자를 먼저 평가한다.
  * `competing`, `evalRight`
*
  * 정리 5.3과 §5.5.3
  * 모든 $`ρ`와 $`e`에 대해 $`\mathrm{eval}\ ρ\ (\mathrm{opt}(e))=\mathrm{eval}\ ρ\ e`이고, $`\mathrm{opt}(E)=x+⟨B⟩`이다. 크기 $`\mathrm{size}(e)`는 $`e`의 마디 수다.
  * `opt_equiv`, `size`
*
  * 정의 6.1과 6.2
  * $`\mathrm{add}`는 꼭대기 값 $`b`를 오른쪽 피연산자로, 그 아래 값 $`a`를 왼쪽 피연산자로 읽고, 모양 오류 $`d`를 $`\mathrm{eval}(d)`로 감싼다. 값이 모자라는 명령은 $`\mathrm{stackUnderflow}(n)`을 낸다. 실행은 첫 오류에서 멈춘다.
  * `step`, `run`
*
  * 정리 6.3과 따름정리 6.4
  * $`\mathrm{run}\ ρ\ (p++q)\ s = (\mathrm{run}\ ρ\ p\ s >>= \mathrm{run}\ ρ\ q)`이다. $`p`가 실패하면 $`p++q`도 같은 오류로 실패한다.
  * `run_append`, `run_append_error`
*
  * §6.3
  * `observeStack`은 실행 결과를 모양과 행의 목록으로, 또는 오류 그대로 보인다.
  * `observeStack`
:::

```lean -show
namespace Chapter07

open Chapter01 (Matrix transpose)
open Chapter02 (Expr Env EvalError eval addMatrices competing SExpr seval)
open Chapter04 (A B D ρA ρD sumExpr bigE)
open Chapter05 (opt opt_equiv sopt size)
open Chapter06 (Instr Stack VMError step run run_append Observation observeStack
  ScaleInstr stepScale runScale)
```

# 번역 규칙과 $`E`의 두 코드
%%%
tag := "translation-rules"
%%%

6장에서 $`x+⟨B⟩`를 번역할 때 규칙 두 개를 따랐다. 더하려면 왼쪽 피연산자의 값을 올리고, 그 위에 오른쪽 피연산자의 값을 올린 뒤 $`\mathrm{add}`를 실행한다. 이 명령은 꼭대기 값을 오른쪽 피연산자로, 그 아래 값을 왼쪽 피연산자로 읽는다. 전치하려면 자식의 값을 올리고 $`\mathrm{transpose}`를 실행한다. 이 규칙을 식의 네 형태마다 적으면 함수가 된다.

*정의 7.1 (코드 생성).* 식 $`e`의 코드 $`G(e)`는 다음 네 등식으로 정한다.

$$`\begin{gathered}G(⟨m⟩)=[\mathrm{push}\ m] \qquad G(x)=[\mathrm{load}\ x] \\ G(T(e))=G(e)++[\mathrm{transpose}] \qquad G(l+r)=G(l)++G(r)++[\mathrm{add}]\end{gathered}`

처음 두 등식은 잎을 명령 하나로 옮기고, 셋째는 “자식의 코드를 실행한 뒤 꼭대기 값을 전치한다”로 읽는다. 넷째는 세 단계로 읽는다. (1) $`G(l)`이 $`l`의 값을 올린다. (2) $`G(r)`이 그 위에 $`r`의 값을 올린다. (3) $`\mathrm{add}`가 $`r`의 값을 오른쪽 피연산자로, $`l`의 값을 왼쪽 피연산자로 꺼내 그 합을 올린다. (2)에서 $`G(r)`은 이미 $`l`의 값이 있는 스택에서 시작하고, §7.2는 이 사실에서 출발한다. Lean은 넷째 우변을 왼쪽으로 묶어 $`(G(l)++G(r))++[\mathrm{add}]`로 읽으며, 이 차이는 §7.3에서 한 번 문제가 된다.

$`G(e)`를 “지금 있는 스택 위에 정확히 $`e`의 값 하나를 올리는 명령”으로 읽고 싶다. 이 읽기는 정의의 일부가 아니다. 정리 7.2가 증명하는 내용이다.

등식을 $`E`에 바깥부터 적용하면 다음과 같다.

$$`\begin{aligned}G(T(T(x+⟨B⟩)))&=G(T(x+⟨B⟩))++[\mathrm{transpose}] \\ &=G(x+⟨B⟩)++[\mathrm{transpose}]++[\mathrm{transpose}] \\ &=G(x)++G(⟨B⟩)++[\mathrm{add}]++[\mathrm{transpose}]++[\mathrm{transpose}] \\ &=[\mathrm{load}\ x,\ \mathrm{push}\ B,\ \mathrm{add},\ \mathrm{transpose},\ \mathrm{transpose}]\end{aligned}`

$`E`의 코드는 명령 다섯 개다. 최적화한 식은 $`\mathrm{opt}(E)=x+⟨B⟩`이므로, 그 코드는 셋째 줄의 앞부분 $`G(\mathrm{opt}(E))=[\mathrm{load}\ x,\ \mathrm{push}\ B,\ \mathrm{add}]`다. 6장에서 손으로 쓴 명령 세 개다. 두 코드는 끝의 전치 두 개만 다르다.

예에는 §6.1의 행렬과 환경을 쓴다. $`ρ_A`는 $`x`에 $`A`를, $`ρ_D`는 $`x`에 $`D`를 주고, 둘 다 $`y`에 $`D`를 준다.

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

호출자가 스택에 $`D`를 저장해 두었고 $`E`의 값을 전치한 결과를 원한다고 하자. 호출자는 시작 스택 $`[D]`에서 $`G(\mathrm{opt}(E))++[\mathrm{transpose}]`를 실행한다. 표는 $`ρ_A`에서 명령마다 그 뒤의 스택을 적는다. 오른쪽 열은 같은 자리에 $`G(E)`의 명령 다섯 개를 넣은 경우다.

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

$`\mathrm{add}` 뒤에 두 열은 모두 $`[S,D]`다. 시작 스택 위에 값 하나 $`S=A+B`가 놓였고, $`D`는 한 번도 읽히지 않았다. 이어서 호출자의 $`\mathrm{transpose}`가 $`[τ(S),D]`를 만든다. 여기서 $`τ(S)=[[−1,2],[0,3],[1,4]]`이다. 오른쪽 열은 도중에 $`[τ(S),D]`를 한 번 더 거치지만, 두 열은 호출자에게 같은 스택을 넘기고 같은 결과로 끝난다.

$`ρ_D`에서 같은 시작 스택 $`[D]`로 실행하면, 최적화한 코드는 $`\mathrm{load}\ x` 뒤 $`[D,D]`, $`\mathrm{push}\ B` 뒤 $`[B,D,D]`에 이른다. 그러면 $`\mathrm{add}`가 왼쪽 $`D`(3×1)와 오른쪽 $`B`(2×3)를 더하다 $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`로 실패한다. 따름정리 6.4에 의해 호출자의 $`\mathrm{transpose}`는 실행되지 않는다. 감싼 오류는 $`ρ_D`에서 $`E`가 내는 첫 오류와 같고, 모양의 순서도 같다.

Lean의 `compile`은 정의 7.1의 등식마다 절 하나를 둔다. 왼쪽의 패턴은 식의 생성자다.

```lean (name := compile)
def compile : Expr → List Instr
  | .lit m => [.push m]
  | .var x => [.load x]
  | .trans e => compile e ++ [.transpose]
  | .add l r => compile l ++ compile r ++ [.add]
```

번역은 함수이고 실패하지 않는다. 실패할 수 있는 것은 코드의 실행뿐이고, 실행의 뜻은 6장이 이미 정했다. 그래서 이 장의 정리는 모두 $`G(e)`의 실행에 관한 등식이고, 정의의 $`++` 하나하나는 증명이 정리 6.3으로 실행을 자를 수 있는 이음매다. $`E`의 두 코드는 정의를 펼치면 나오므로 `rfl`이 확인한다. `#guard`는 표의 스택 두 개를 확인한다. 생성 코드가 끝날 때의 $`[S,D]`와 호출자의 전치 뒤의 $`[τ(S),D]`다.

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

가장 단순한 진술은 빈 스택에서 시작한다. $`\mathrm{eval}\ ρ\ e=\mathrm{ok}(m)`이면 $`\mathrm{run}\ ρ\ (G(e))\ []=\mathrm{ok}([m])`이고, $`\mathrm{eval}\ ρ\ e=\mathrm{error}(d)`이면 실행은 $`\mathrm{error}(\mathrm{eval}(d))`를 낸다. 이 진술은 참이지만 $`e`에 대한 귀납으로는 증명되지 않는다. 오른쪽 피연산자가 다시 덧셈인 식을 보면 이유가 드러난다.

```lean (name := nested)
def nested : Expr := .add (.lit B) (.add (.var "x") (.lit B))

example : compile nested = [.push B, .load "x", .push B, .add, .add] := rfl
```

$`\mathrm{nested}=⟨B⟩+(x+⟨B⟩)`의 코드는 $`[\mathrm{push}\ B]`, 그다음 $`x+⟨B⟩`의 명령 세 개, 마지막으로 바깥 $`\mathrm{add}`다. $`ρ_A`에서 빈 스택으로 실행하면 $`[B]`, $`[A,B]`, $`[B,A,B]`, $`[S,B]`를 거치고, 마지막 $`\mathrm{add}`가 $`B+S=[[0,1,2],[3,4,5]]`를 남긴다. 오른쪽 피연산자의 코드가 시작할 때 스택은 $`[]`가 아니라 $`[B]`다.

$`e`에 대한 귀납에서 덧셈의 오른쪽 피연산자 $`r`에 대한 귀납가정도 빈 스택에 관한 것이 된다. 곧 $`[]`에서 $`G(r)`을 실행하면 $`[b]`가 나온다는 가정이다. 증명에 필요한 것은 “$`[a]`에서 $`G(r)`을 실행하면 $`[b,a]`가 나온다”이고, 이 가정은 그것을 말하지 않는다. 전치 $`T(c)`에는 이런 빈틈이 없다. $`G(c)`가 $`G(T(c))`와 같은 스택에서 시작하기 때문이다. 다른 스택에서 시작하는 것은 덧셈의 오른쪽 피연산자뿐이다.

해법은 시작 스택을 임의의 $`s`로 둔 더 강한 진술이다. 그러면 귀납가정도 모든 스택에서 성립하고, 오른쪽 피연산자는 그것을 $`a::s`에서 쓴다. 진술이 강해져서 귀납이 통과한다. 6장이 정리 6.3의 시작 스택을 일반화한 것과 같은 이유다. 빈 스택 진술은 $`s=[]`인 경우다.

호출자에게는 이 자유가 두 번 필요하다. 시작 스택 $`s`를 고르고, 자기 코드 $`k`를 뒤에 붙인다. 정리 7.2는 생성 코드만 놓고 $`s`를 다룬다. 정리 7.4는 $`k`와 최적화기를 더하고, 거기서 정리 6.3이 새 귀납 없이 $`k`를 처리한다.

# 생성 코드와 시작 스택
%%%
tag := "compile-stack"
%%%

결론을 말로 쓰면 이렇다. 소스가 $`m`으로 성공하면 생성 코드는 시작 스택 $`s` 위에 $`m`을 올리고 $`s`는 건드리지 않는다. 소스가 첫 오류 $`d`로 실패하면 코드는 기계 오류 $`\mathrm{eval}(d)`로 실패한다. 정리 7.2는 이 문장을 우변이 소스의 결과에 따라 갈리는 등식 하나로 쓴다.

:::annotatedFormula
$`\mathrm{run}\ \rho\ (G(l) \mathbin{+\!+} G(r) \mathbin{+\!+} [\mathrm{add}])\ s \;=\; \mathrm{run}\ \rho\ (G(l))\ s \;\gg\!=\; \mathrm{run}\ \rho\ (G(r) \mathbin{+\!+} [\mathrm{add}])`

*첫째 이음매 (`List.append_assoc` + `run_append`)*: `(G(l) ++ G(r)) ++ [.add]` 명령열을 `G(l) ++ (G(r) ++ [.add])`로 다시 묶어 시작 스택 `s`에서 `ihL`을 먼저 적용한다.

*둘째 이음매 (더 깊어진 스택 `a :: s`)*: `eval ρ l = .ok a`일 때 `G(r) ++ [.add]`를 한 번 더 잘라 `a :: s`에서 `ihR`을 적용하면, `.add` 명령이 `b :: a :: s`를 받아 `(a + b) :: s`를 남긴다.
:::

*증명 전략.* 식 나무 `e`에 대해 구조적 귀납을 하되 *시작 스택 `s`를 일반화*한다(`induction e generalizing s with`). `.trans`와 `.add` 갈래에서는 부분식의 `compile c`를 절대 안쪽까지 펼치지 않는다. `compile l`과 `compile r`을 불투명한 명령열 부품으로 두고 `++` 이음매마다 `run_append`(정리 6.3)로 자른 뒤, `ihL`(스택 `s`)과 `ihR`(스택 `a :: s`)로 고쳐 쓰고 `eval ρ l`, `eval ρ r` 결과를 경우로 나누면 양변이 똑같은 `addMatrices a b` 호출로 만나 닫힌다.

*정리 7.2 (생성 코드와 시작 스택).* 모든 환경 $`ρ`, 식 $`e`, 스택 $`s`에 대해, $`\mathrm{eval}\ ρ\ e=\mathrm{ok}(m)`이면 $`\mathrm{run}\ ρ\ (G(e))\ s=\mathrm{ok}(m::s)`이고, $`\mathrm{eval}\ ρ\ e=\mathrm{error}(d)`이면 $`\mathrm{run}\ ρ\ (G(e))\ s=\mathrm{error}(\mathrm{eval}(d))`이다.

_증명._ $`e`에 대한 구조적 귀납으로 증명하되, 귀납가정은 모든 스택에서 성립하게 둔다. 자식 $`c`에 대해 귀납가정은 모든 $`s'`에 대해 $`G(c)`를 $`s'`에서 실행하면 위의 결과가 나온다고 말한다.

_경우 $`⟨m⟩`과 $`x`._ 명령 하나가 $`\mathrm{ok}(m::s)` 또는 $`\mathrm{ok}(ρ(x)::s)`를 내고, 소스는 $`\mathrm{ok}(m)` 또는 $`\mathrm{ok}(ρ(x))`를 낸다.

_경우 $`T(c)`._ $`G(T(c))=G(c)++[\mathrm{transpose}]`다. 정리 6.3이 이음매에서 실행을 $`\mathrm{run}\ ρ\ (G(c))\ s>>=\mathrm{run}\ ρ\ [\mathrm{transpose}]`로 자르고, $`s`에서 쓴 귀납가정이 앞부분을 준다. $`c`가 $`\mathrm{error}(d)`로 실패하면 앞부분은 $`\mathrm{error}(\mathrm{eval}(d))`이고 `>>=`가 이를 돌려주며, $`T(c)`도 같은 $`d`로 실패한다. $`c`가 $`m`으로 성공하면 앞부분은 $`\mathrm{ok}(m::s)`이고, $`\mathrm{transpose}`가 $`\mathrm{ok}(τ(m)::s)`를 낸다. $`s` 위에 놓인 $`T(c)`의 값이다.

_경우 $`l+r`._ 코드를 $`G(l)++(G(r)++[\mathrm{add}])`로 다시 묶는다. 정리 6.3으로 $`G(l)` 뒤를 자르고, $`l`의 귀납가정을 $`s`에서 쓴다.

* _$`l`이 $`\mathrm{error}(d)`로 실패하면_ 나머지는 실행되지 않고, 소스도 $`r`을 평가하지 않은 채 $`d`로 실패한다.
* _$`l`이 $`a`로 성공하면_ 나머지 $`G(r)++[\mathrm{add}]`가 $`a::s`에서 실행된다. 다시 $`G(r)` 뒤를 자르고 $`r`의 귀납가정을 스택 $`a::s`에서 쓴다. 귀납가정이 모든 스택에서 성립해야 했던 것은 바로 이 쓰임 때문이다.
  * _$`r`이 $`\mathrm{error}(d)`로 실패하면_ $`\mathrm{add}`는 실행되지 않고, 소스도 같은 $`d`로 실패한다.
  * _$`r`이 $`b`로 성공하면_ 스택은 $`b::a::s`이고, $`\mathrm{add}`는 $`b`를 오른쪽 피연산자로, $`a`를 왼쪽 피연산자로 읽는다. $`a+b=m`이면 $`\mathrm{ok}(m::s)`를, 모양이 다르면 $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(\mathrm{shape}\ a,\ \mathrm{shape}\ b)))`를 낸다. 소스도 같은 $`a`와 $`b`를 같은 순서로 더한다. □

마지막 경우에서 두 순서가 맞아야 했다. 소스가 $`l`을 먼저 평가하듯 코드는 $`G(l)`을 먼저 실행한다. 그리고 소스가 $`l`의 모양을 먼저 적듯 $`\mathrm{add}`는 먼저 올라온 값을 왼쪽 피연산자로 읽는다. 어느 한 순서를 틀린 번역도 성공할 때는 맞는 값을 낼 수 있지만, 오류는 달라진다. §7.5가 그런 번역을 보인다.

Lean 증명도 같은 경우로 나뉜다. 진술의 우변은 `eval ρ e`에 대한 `match`다. `cases`가 그 계산을 생성자 하나로 바꾸면 `match`는 한 가지로 계산된다. 표에서 `R u t`는 식 `u`와 스택 `t`에 대한 그 `match`, 곧 `match eval ρ u with | .ok m => .ok (m :: t) | .error d => .error (.eval d)`의 줄임이다. 표는 경우 `add l r ihL ihR`에서 단계마다 그 뒤의 목표를 보인다.

:::table +header
*
  * 전술
  * 그 뒤의 목표
*
  * (경우의 시작)
  * `⊢ run ρ (compile (.add l r)) s = R (.add l r) s`
*
  * `rw [compile, List.append_assoc, run_append, ihL]`
  * `⊢ R l s >>= run ρ (compile r ++ [.add]) = R (.add l r) s`
*
  * `simp only [eval]`
  * 오른쪽에서 `eval ρ (.add l r)`가 `l`, `r`, `addMatrices`를 차례로 계산하는 `do` 블록이 된다.
*
  * `cases eval ρ l with`의 가지 `error d`
  * 양쪽이 모두 `.error (.eval d)`로 계산되어 `rfl`이 목표를 닫는다.
*
  * 가지 `ok a`, `change run ρ (compile r ++ [.add]) (a :: s) = _`
  * `⊢ run ρ (compile r ++ [.add]) (a :: s) = …`, 오른쪽의 `eval ρ l` 자리에는 `.ok a`가 들어간다.
*
  * `rw [run_append, ihR]`
  * `⊢ R r (a :: s) >>= run ρ [.add] = …`
*
  * `cases eval ρ r with`의 가지 `error d`
  * 양쪽이 모두 `.error (.eval d)`로 계산되어 `rfl`이 목표를 닫는다.
*
  * 가지 `ok b`, `change …`, `simp only [run, step]`
  * 왼쪽은 `b :: a :: s`에서 `add`의 한 걸음, 오른쪽은 `match addMatrices a b with …`다. `cases addMatrices a b <;> rfl`이 두 결과를 모두 닫는다.
:::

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

`t₁ <;> t₂`는 `t₁`이 남긴 모든 목표에 `t₂`를 실행한다. 경우 `trans`에서 `cases eval ρ c`는 성공과 실패를 남기고, `rfl`이 둘 다 닫는다. 경우 `add`에서는 가지마다 필요한 전술이 달라서 `cases … with`로 가지를 따로 쓴다. 두 `change` 줄은 정의상 같은 꼴로 목표를 다시 적는다. 왼쪽 부분을 처리한 뒤 목표에는 `Except.ok (a :: s) >>= run ρ (compile r ++ [.add])`가 있다. `rw [run_append]`가 다음 이음매를 찾으려면 목표가 `run ρ (compile r ++ [.add]) (a :: s)` 꼴이어야 한다. 마지막 `change`는 오른쪽을 `addMatrices a b`에 대한 `match`로 적어, 한 번의 경우 나누기로 양쪽을 함께 처리하게 한다.

정리 7.2에서 두 가지가 한눈에 보여 주는 결과가 하나 나온다. 어느 쪽도 스택 부족이 아니다.

*따름정리 7.3 (생성 코드는 스택 부족을 내지 않는다).* 모든 $`ρ`, $`e`, $`s`, $`n`에 대해 $`\mathrm{run}\ ρ\ (G(e))\ s≠\mathrm{error}(\mathrm{stackUnderflow}(n))`이다.

_증명._ 정리 7.2에 의해 실행은 $`\mathrm{ok}(m::s)` 또는 $`\mathrm{error}(\mathrm{eval}(d))`를 내고, 둘 다 $`\mathrm{error}(\mathrm{stackUnderflow}(n))`이 아니다. □

따름정리는 빈 스택에서도, 모양이 맞지 않는 입력에서도 성립한다. 코드의 $`\mathrm{add}`는 늘 $`G(l)`과 $`G(r)`이 하나씩 올린 두 값 위에서 실행되고, $`\mathrm{transpose}`는 $`G(c)`가 올린 값 위에서 실행된다. 생성 코드는 읽는 값을 모두 스스로 마련하므로, 실행 중의 스택 부족은 호출자의 코드에서 온다(§7.6.2). Lean에서는 `rw [compile_stack]`이 실행을 `match`로 바꾸고, 각 가지에서 `cases h`가 가정이 서로 다른 생성자를 같다고 함을 확인한다.

```lean (name := compile_no_underflow)
theorem compile_no_underflow (ρ : Env) (e : Expr) (s : Stack) (n : Nat) :
    run ρ (compile e) s ≠ .error (.stackUnderflow n) := by
  rw [compile_stack]
  cases eval ρ e <;> intro h <;> cases h
```

정리 7.2의 증명에는 놓치기 쉬운 단계가 둘 있다. 첫째는 `generalizing s`다. 이것이 없으면 가정 `ihR`은 스택 `s` 하나에 대해서만 말하는데, 오른쪽 코드는 `a :: s`에서 실행된다. 아래 조각에서 `rw [ihR]`는 패턴을 찾지 못하고, `fail_if_success`가 그 실패를 기록한다. 목표를 닫는 것은 모든 스택에 대해 진술한 정리 7.2 자신뿐이다. `set_option` 줄은 가정을 `fail_if_success` 안에서만 쓸 때 나는 경고를 끈다.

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

둘째는 이음매다. `compile (.add l r)`는 `(compile l ++ compile r) ++ [.add]`다. 그래서 `rw [run_append]`는 마지막 `add` 앞을 자르고, `ihL`이 고쳐 쓸 `run ρ (compile l) …`가 나타나지 않는다. 증명은 먼저 `List.append_assoc`로 괄호를 옮긴다. 종이 증명의 다시 묶는 단계다.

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

§7.1의 호출자는 최적화한 식의 코드를 자기 스택 $`s`에서 실행한 뒤 자기 코드 $`k`를 실행한다. 호출자가 알아야 할 것은 $`k`가 어떤 스택에서 시작하는지, 또는 $`k`가 시작하기는 하는지다. 그 답은 최적화 전의 소스 $`e`만 보고 정해져야 한다. 프로그래머가 쓴 것은 $`e`이기 때문이다.

*정리 7.4 (최적화한 코드와 후속 코드).* 모든 환경 $`ρ`, 식 $`e`, 스택 $`s`, 명령열 $`k`에 대해, $`\mathrm{eval}\ ρ\ e=\mathrm{ok}(m)`이면 $`\mathrm{run}\ ρ\ (G(\mathrm{opt}(e))++k)\ s=\mathrm{run}\ ρ\ k\ (m::s)`이고, $`\mathrm{eval}\ ρ\ e=\mathrm{error}(d)`이면 $`\mathrm{run}\ ρ\ (G(\mathrm{opt}(e))++k)\ s=\mathrm{error}(\mathrm{eval}(d))`이다.

소스가 $`m`으로 성공하면 $`k`는 $`m::s`에서 시작한다. 소스가 실패하면 $`k`는 시작하지 않고 소스의 첫 오류가 결과다. 첫째 경우에는 $`k`가 최종 결과를 정하고, 그 자신이 실패할 수도 있다. 정리는 $`k`가 무엇을 받는지 말할 뿐, $`k`가 그것으로 무엇을 하는지는 말하지 않는다.

_증명._ 새 귀납 없이 등식 세 줄의 사슬로 증명한다.

$$`\begin{aligned}&\mathrm{run}\ ρ\ (G(\mathrm{opt}(e))++k)\ s && \\ &=\mathrm{run}\ ρ\ (G(\mathrm{opt}(e)))\ s>>=\mathrm{run}\ ρ\ k && (6.3) \\ &=R_{\mathrm{opt}(e)}>>=\mathrm{run}\ ρ\ k && (7.2) \\ &=R_{e}>>=\mathrm{run}\ ρ\ k && (5.3)\end{aligned}`

여기서 $`R_u`는 $`u`에 대한 정리 7.2의 우변이다. $`\mathrm{eval}\ ρ\ u=\mathrm{ok}(m)`이면 $`\mathrm{ok}(m::s)`이고, $`\mathrm{eval}\ ρ\ u=\mathrm{error}(d)`이면 $`\mathrm{error}(\mathrm{eval}(d))`다. 첫 줄은 생성 코드와 $`k` 사이의 이음매를 자른다. 둘째 줄은 정리 7.2를 $`\mathrm{opt}(e)`에 쓴다. 이 정리는 모든 식에서 성립하므로 쓸 수 있다. 셋째 줄은 정리 5.3이 주는 $`\mathrm{eval}\ ρ\ (\mathrm{opt}(e))=\mathrm{eval}\ ρ\ e`로 $`R_{\mathrm{opt}(e)}`를 $`R_e`로 바꾼다. 마지막으로 `>>=`를 계산한다. $`\mathrm{ok}(m::s)>>=\mathrm{run}\ ρ\ k`는 $`\mathrm{run}\ ρ\ k\ (m::s)`이고, $`\mathrm{error}(\mathrm{eval}(d))`는 그대로 돌아온다. □

줄마다 결과 하나를 인용한다. 정리 6.3은 코드를 자르고, 정리 7.2는 실행을 평가로 바꾸며, 정리 5.3은 최적화기를 걷어 낸다. 셋째 줄을 빼면 같은 사슬이 $`G(e)++k`에 대한 같은 정리를 증명하고, 이것이 과제 [C07-PLAIN](chapter-07/index.html#C07-PLAIN)이다.

Lean의 `calc`는 종이의 사슬을 그대로 쓴다. 첫 줄은 출발하는 식과 첫 등식을 준다. 이후의 줄 `_ = e := h`는 다음 식 `e`와 그 근거 `h`를 주고, `_`는 바로 윗줄의 우변을 뜻한다.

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

첫 근거 `run_append ρ _ k s`는 정리 6.3을 적용한다. 둘째 줄에서 `rw [compile_stack]`이 왼쪽의 실행을 정리 7.2의 `match`로 바꾸면 두 변이 같아진다. 셋째 줄은 정리 5.3을 환경 `ρ`에 쓴 등식 `opt_equiv e ρ`로 고쳐 쓰고, 소스의 결과로 경우를 나눈다.

둘째 줄에는 함정이 있다. Lean은 진술 안의 `match`마다 보조 함수를 만든다. 여기서 `rw`만으로 줄이 닫히는 것은 같은 파일의 정리 7.2가 같은 꼴의 `match`를 이미 만들었고 Lean이 그 함수를 다시 쓰기 때문이다. 다른 파일에서는 두 `match`가 `compile_stack.match_1`과 새 정리의 `match_1`처럼 서로 다른 함수가 된다. 그러면 화면에서는 두 변이 같아 보여도 `rw`가 끝에 시도하는 `rfl`이 실패한다. 두 함수는 펼치면 같은 정의이므로 `rfl`을 한 번 더 쓰면 목표가 닫힌다. [C07-PLAIN 풀이](chapter-07/index.html#sol-C07-PLAIN)가 그 예다.

표는 같은 생성 코드를 세 호출자에서 실행한다. 마지막 열이 최종 결과다.

:::table +header
*
  * $`x`
  * 시작 스택 $`s`
  * 후속 코드 $`k`
  * 정리 7.4가 말하는 것
  * 최종 결과
*
  * $`A`
  * $`[D]`
  * $`[\mathrm{transpose}]`
  * $`[S,D]`에서 $`k` 실행
  * $`\mathrm{ok}([τ(S),D])`
*
  * $`A`
  * $`[]`
  * $`[\mathrm{add}]`
  * $`[S]`에서 $`k` 실행
  * $`\mathrm{error}(\mathrm{stackUnderflow}(2))`
*
  * $`D`
  * $`[]`
  * $`[\mathrm{add}]`
  * 소스 오류, $`k`는 실행되지 않음
  * $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`
:::

첫 호출은 §7.1의 실행이다. 둘째 호출에서는 소스가 성공하지만 실행은 실패한다. 후속 $`\mathrm{add}`가 값 두 개를 필요로 할 때 스택에는 $`S` 하나뿐이다. 피연산자를 하나만 준비한 호출자의 잘못이다. 셋째 호출은 후속 코드가 같지만 오류가 다르다. 소스가 먼저 실패하므로 후속 $`\mathrm{add}`는 시작하지 않는다. `#guard` 줄이 마지막 열을 확인한다.

```lean (name := three_calls)
#guard observeStack (run ρA (compile (opt bigE) ++ [.transpose]) [D]) ==
  .ok [((3, 2), [[-1, 2], [0, 3], [1, 4]]), ((3, 1), [[2], [1], [0]])]
#guard observeStack (run ρA (compile (opt bigE) ++ [.add]) []) ==
  .error (.stackUnderflow 2)
#guard observeStack (run ρD (compile (opt bigE) ++ [.add]) []) ==
  .error (.eval (.shapeMismatch (3, 1) (2, 3)))
```

# 왼쪽부터 번역해야 하는 이유
%%%
tag := "left-first-translation"
%%%

정의 7.1의 넷째 등식에서 두 자식의 코드 순서를 바꾸어 보자. 그러면 $`G'(l+r)=G'(r)++G'(l)++[\mathrm{add}]`이고, 나머지 세 등식은 그대로다. Lean에서 이 번역은 `rightFirst`다.

```lean (name := rightFirst)
def rightFirst : Expr → List Instr
  | .lit m => [.push m]
  | .var x => [.load x]
  | .trans e => rightFirst e ++ [.transpose]
  | .add l r => rightFirst r ++ rightFirst l ++ [.add]
```

성공하는 입력에서는 이 실수가 드러나지 않는다. $`G'(x+⟨B⟩)=[\mathrm{push}\ B,\ \mathrm{load}\ x,\ \mathrm{add}]`이므로, $`ρ_A`에서 $`\mathrm{add}`는 $`B`를 왼쪽 피연산자로, $`A`를 오른쪽 피연산자로 읽어 $`B+A`를 계산한다. 정수 덧셈은 교환법칙을 만족하므로 $`B+A=A+B=S`다. 일반적으로 모양이 같은 두 행렬은 $`b+a=a+b`이고, 모양이 같다는 조건도 대칭이다. 그래서 소스가 성공할 때마다 `rightFirst`는 `compile`과 같은 스택을 남긴다. `addMatrices_swap`과 `rightFirst_ok`가 이를 증명한다. 둘째는 두 피연산자를 맞바꾼 정리 7.2의 귀납이다.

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

따라서 성공하는 입력만으로 시험하면 이 결함을 찾을 수 없고, 실패하는 입력이라야 찾는다. [§2.6.2](chapter-02/index.html#subexpression-observations)의 식 `competing`, 곧 $`(x+y)+(T(x)+y)`를 $`ρ_A`에서 보자. 여기서 $`x=A`(2×3), $`y=D`(3×1)이다. 두 자식이 모두 실패한다. 첫 블록은 2장의 정의가 이 식임을 확인한다.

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

소스는 왼쪽 합 $`x+y`를 먼저 평가해 $`A`의 모양을 먼저 적은 $`\mathrm{mismatch}(2×3,\,3×1)`로 실패하고, 오른쪽 합은 평가하지 않는다. `compile`의 코드는 $`[D,A]`를 만든 뒤 첫 $`\mathrm{add}`에서 같은 오류로 실패한다. 정리 7.2가 말하는 그대로다. `rightFirst`의 코드는 오른쪽 합을 먼저, 그 안에서도 피연산자 $`y`를 먼저 실행한다. $`\mathrm{load}\ y`가 $`[D]`, $`\mathrm{load}\ x`가 $`[A,D]`, $`\mathrm{transpose}`가 $`[τ(A),D]`를 만든다. 여기서 $`τ(A)=[[−2,1],[−1,2],[0,3]]`는 3×2다. 이어서 $`\mathrm{add}`가 $`D`를 왼쪽, $`τ(A)`를 오른쪽 피연산자로 읽어 $`\mathrm{mismatch}(3×1,\,3×2)`로 실패한다. 다른 합에서 나온 오류이고, 두 모양의 순서도 반대다.

어느 합이 먼저 실패하는지와 어느 모양을 먼저 적는지는 별개의 선택이다. 여기서는 두 자식이 모두 실패하므로 뿌리의 덧셈은 어느 계산에서도 실행되지 않고, 가능한 오류는 넷이다.

:::table +header
*
  * 실패하는 합
  * 왼쪽 피연산자의 모양 먼저(소스의 순서)
  * 오른쪽 피연산자의 모양 먼저
*
  * 왼쪽 합 $`x+y`
  * $`\mathrm{mismatch}(2×3,\,3×1)`　← 소스, `compile`
  * $`\mathrm{mismatch}(3×1,\,2×3)`
*
  * 오른쪽 합 $`T(x)+y`
  * $`\mathrm{mismatch}(3×2,\,3×1)`
  * $`\mathrm{mismatch}(3×1,\,3×2)`　← `rightFirst`
:::

행은 평가 순서에서, 열은 피연산자의 순서에서 갈린다. 정리 7.2가 필요로 한 두 순서다. [§2.6.3](chapter-02/index.html#right-first-evaluation)의 `evalRight`는 평가 순서만 바꾼다. 오른쪽 합에 먼저 들어가 $`D`, 그다음 $`τ(A)`를 얻고, 왼쪽 모양을 먼저 적은 $`\mathrm{mismatch}(3×2,\,3×1)`로 실패한다. 왼쪽 아래 칸이다. `rightFirst`는 같은 순서로 값을 계산하지만, 그 $`\mathrm{add}`는 먼저 계산되어 아래에 있는 값을 왼쪽 피연산자로 읽는다. 그래서 소스의 왼쪽 피연산자 $`τ(A)`가 오른쪽으로 가고, 오류는 오른쪽 아래 칸에 놓인다. $`x+⟨B⟩`처럼 덧셈이 하나면 피연산자 순서만 드러난다. $`ρ_D`에서 소스는 $`\mathrm{mismatch}(3×1,\,2×3)`을, `rightFirst`는 $`\mathrm{mismatch}(2×3,\,3×1)`을 낸다([C07-ORDER](chapter-07/index.html#C07-ORDER)).

`rightFirst`에서는 정리 7.2 증명의 덧셈 경우가 두 군데서 깨진다. 두 자식이 모두 실패하면 그 코드는 $`l`이 아니라 $`r`의 오류를 낸다. 두 자식이 모양이 다른 값으로 성공하면 스택은 $`a::b::s`이고, $`\mathrm{add}`는 $`\mathrm{mismatch}(\mathrm{shape}\ b,\ \mathrm{shape}\ a)`를 낸다. 입력 하나로 진술 전체를 반박할 수 있다.

*명제 7.5 (오른쪽 먼저 번역은 틀린다).* $`G` 대신 $`G'`를 넣은 정리 7.2의 등식은 모든 $`ρ`, $`e`, $`s`에서 성립하지는 않는다.

_증명._ `competing`, $`ρ_A`, 빈 스택에서 좌변은 $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,3×2)))`이고 우변은 $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(2×3,\,3×1)))`이다. □

Lean의 `rightFirst_wrong`은 가정한 등식을 이 입력에 적용한다. `congrArg f h`는 등식 `h : u = v`에서 `f u = f v`를 얻으며, 여기서 `f`는 함수 `observeStack`이다. `revert`는 그 결과 가정을 목표로 되돌려, `decide`가 함의 전체를 계산해 두 관찰이 다름을 찾게 한다.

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

오른쪽부터 평가하는 언어도 얼마든지 정의할 수 있고, 그 언어에는 그에 맞는 번역이 있다. 번역은 소스 의미론이 약속한 순서를 따라야 하고, 이것이 교훈이다. `evalRight`에 대해서도 `rightFirst`는 모양의 순서를 틀리므로, 고치려면 꼭대기의 두 값을 맞바꾸는 명령 같은 장치가 더 필요하다. 이 장의 소스는 왼쪽부터 평가하고 왼쪽 모양을 먼저 적으므로, 왼쪽 자식의 코드가 먼저 오고 $`\mathrm{add}`는 먼저 올라온 값을 왼쪽 피연산자로 읽는다.

# 더 나아가기
%%%
tag := "ch07-going-further"
%%%

본문은 정리 7.4와 명제 7.5에서 끝난다. 이 절은 같은 결과를 귀납 하나로 증명하고, 경계에서 시험하고, 거꾸로 읽고, 생성 코드의 명령 수를 센다.

## 직접 귀납으로 쓴 정확성
%%%
tag := "direct-induction"
%%%

$`\mathrm{opt}`가 없는 정리 7.4는 시작 스택 $`s`와 후속 코드 $`k`를 함께 일반화한, 식에 대한 귀납 하나로도 증명된다.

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

두 증명 모두 옳다. 직접 증명의 덧셈 경우에서는 후속 코드가 `.add :: k`로 펼쳐지므로, 생성 코드가 하는 일과 호출자의 코드가 하는 일이 한 목표에 섞인다. 나눈 증명은 둘을 떼어 둔다. 정리 7.2는 생성 코드만 다루므로 진술이 짧고, 따름정리 7.3을 바로 준다. 정리 6.3이 호출자의 코드를 붙이고, 정리 5.3이 최적화기를 넣으며, 정리 7.4는 셋을 잇기만 한다. 다른 코드 생성기라면 정리 7.2만 새로 증명하면 된다.

직접 증명 `compile_correct_direct`의 `add l r` 경우를 들여다보면 다단계 컴파일러 증명이 왜 하나의 *귀납가정* 안에서 *시작 스택* `s`와 *후속 코드* `k`를 함께 일반화하곤 하는지도 분명해진다. `(compile l ++ compile r ++ [.add]) ++ k`를 `compile l ++ (compile r ++ .add :: k)`로 다시 묶고 나면 두 자식 가운데 어느 쪽도 바깥의 쌍 `(s, k)`로 실행되지 않는다. 왼쪽 자식은 뒤따르는 코드가 바뀌고, 오른쪽 자식은 스택과 뒤따르는 코드가 둘 다 바뀐다. 10장은 함수 등식 `run_append` 대신 작은걸음 실행 관계를 다룰 때 이 이중 일반화를 그대로 다시 쓴다.

:::table +header
*
  * `add l r` 안의 부분식
  * 귀납가정에 넘기는 시작 스택
  * 귀납가정에 넘기는 뒷부분 후속 코드
  * 고정된 `(s, k)`로는 실패하는 이유
*
  * 바깥 식 `l + r`
  * `s`
  * `k`
  * (분할 전 바깥 목표)
*
  * 왼쪽 자식 `l` (`ihL`)
  * `s`
  * `compile r ++ .add :: k`
  * `k`를 임의의 뒷부분 목록으로 일반화하지 않으면 적용 불가
*
  * 오른쪽 자식 `r` (`eval ρ l = .ok a` 뒤의 `ihR`)
  * `a :: s`
  * `.add :: k`
  * `s`와 `k`를 둘 다 함께 일반화하지 않으면 적용 불가
:::

## 경계 사례
%%%
tag := "boundary-cases"
%%%

읽기 전에 각 진술의 참거짓을 예측해 보자. 진술 1, 2, 4에서 시작 스택은 비어 있다.

1. $`\mathrm{run}\ ρ_A\ (G(\mathrm{opt}(E))++[\mathrm{add}])\ []=\mathrm{error}(\mathrm{stackUnderflow}(2))`
1. $`\mathrm{run}\ ρ_D\ (G(\mathrm{opt}(E))++[\mathrm{add}])\ []=\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`
1. 모든 $`ρ`, $`s`, $`k`에 대해 $`\mathrm{run}\ ρ\ (G(E)++k)\ s=\mathrm{run}\ ρ\ (G(\mathrm{opt}(E))++k)\ s`
1. $`\mathrm{run}\ ρ_D\ ([\mathrm{transpose}]++(G(\mathrm{opt}(E))++[\mathrm{add}]))\ []=\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`

*1은 참이다.* 소스가 $`S`로 성공하므로 정리 7.4에 의해 후속 코드 $`[\mathrm{add}]`는 $`[S]`에서 시작해 스택 부족을 낸다. 따름정리 7.3에 의해 생성 코드는 스택 부족을 내지 않으므로, 실패한 $`\mathrm{add}`는 호출자의 것이다. 결과만으로는 어느 $`\mathrm{add}`가 실패했는지 알 수 없고, 정리가 그것을 알려 준다.

*2는 참이다.* $`ρ_D`에서는 소스가 먼저 실패하므로 후속 코드는 시작하지 않는다. 실행되었다면 진술 1처럼 스택 부족을 냈을 것이다. 실행은 첫 오류만 알리고, 여기서는 소스의 오류가 호출자의 오류를 가린다.

*3은 참이다.* 두 코드는 명령이 다섯 개와 세 개이고, 실행 중의 스택도 다르다. $`G(E)`는 $`[τ(S),D]`를 한 번 더 거친다(§7.1). 그러나 정리 7.4와 $`\mathrm{opt}`를 뺀 그 판은 양쪽을 같은 $`\mathrm{eval}\ ρ\ E`에서 계산한다. 여기서 “같다”는 호출자가 받는 결과가 같다는 뜻이지 중간 스택이 같다는 뜻이 아니다. 4장의 $`≈`가 최종 결과만 비교하는 것과 같다.

*4는 거짓이다.* 준비 코드 $`[\mathrm{transpose}]`가 먼저 실행되어 빈 스택에서 $`\mathrm{stackUnderflow}(1)`로 실패하고, 따름정리 6.4에 의해 그 뒤는 실행되지 않는다. 정리 7.4는 생성 코드에서 시작하는 실행에 관한 정리다. 준비 코드 $`p`는 먼저 정리 6.3으로 떼어 내고 성공함을 보여야 한다. 준비 코드가 $`[\mathrm{push}\ B]`이면 $`p`가 성공하고, 같은 실행은 소스의 오류로 끝난다. 과제 [C07-REJECT](chapter-07/index.html#C07-REJECT)가 이를 일반적으로 증명한다.

```lean (name := prepare)
#guard observeStack (run ρD ([.transpose] ++ (compile (opt bigE) ++ [.add])) []) ==
  .error (.stackUnderflow 1)
#guard observeStack (run ρD ([.push B] ++ (compile (opt bigE) ++ [.add])) []) ==
  .error (.eval (.shapeMismatch (3, 1) (2, 3)))
```

이렇게 정리 7.4는 실행을 호출자의 준비, 생성 코드, 호출자의 후속 코드로 나누고, 가운데 부분의 결과를 소스만으로 정한다. 첫 부분이 실패하면 정리는 적용되지 않는다. 마지막 부분은 여전히 실패할 수 있지만, 호출자는 그 부분이 받는 스택을 정확히 안다.

## 정리를 거꾸로 읽기
%%%
tag := "reading-backwards"
%%%

정리 7.2와 7.4는 함의가 아니라 등식이므로 정리 7.2는 거꾸로도 읽힌다. 생성 코드가 $`\mathrm{ok}(m::s)`로 끝났다면 소스는 $`m`으로 성공했다. 오류 가지는 $`\mathrm{ok}`가 아니기 때문이다. 소스와 기계가 모두 결정적인 함수이므로 가능한 일이다. 비결정성이 있거나 끝나지 않는 실행이 있는 언어에서는 두 방향을 시뮬레이션으로 따로 증명해야 하고, 더 읽을거리가 이를 다룬다.

```lean
theorem compile_ok_source (ρ : Env) (e : Expr) (s : Stack) (m : Matrix)
    (h : run ρ (compile e) s = .ok (m :: s)) : eval ρ e = .ok m := by
  rw [compile_stack] at h
  cases he : eval ρ e with
  | error d => rw [he] at h; cases h
  | ok m' => rw [he] at h; cases h; rfl
```

거꾸로 읽기는 생성 코드의 끝에서 멈춘다. 후속 코드가 실행되면 최종 스택은 그 코드의 결과이고, 소스의 값을 보여 주지 않아도 된다. 아래에서 소스 $`⟨D⟩`는 $`D`(3×1)를 내지만, 후속 코드 $`[\mathrm{transpose}]` 뒤의 스택에는 $`τ(D)`(1×3)가 있다. 정리 7.4는 소스의 결과에서 최종 결과를 계산할 뿐, 거꾸로는 아니다.

```lean
example : run ρA (compile (.lit D) ++ [.transpose]) [] = .ok [transpose D] := rfl

example : eval ρA (.lit D) = .ok D := rfl

example : transpose D ≠ D := fun h => by
  have rows := congrArg Matrix.rows h
  revert rows
  decide
```

왜 결정성이 있어야 정방향 *정확성*에서 역방향 *정확성*이 따라 나오는지를 구체적으로 확인하기 위해, 엉뚱한 전이 하나가 더 들어간 결함 있는 프로세서를 두 갈래 실행 관계 `GlitchRun`으로 모형화해 보자. 첫째 *생성자* `honest`는 정상적인 결정적 실행 결과 `run ρ code s`를 허용한다. 둘째 *생성자* `skipTrans`는 `p ++ [.transpose]` 꼴의 모든 *명령* 목록에서 비정상 전이를 하나 더 허용한다. 마지막 `.transpose`를 실행하는 대신 슬그머니 버리고 `run ρ p s`로 끝나는 갈래다.

빈 *스택*과 환경 $`ρ_A`에서 `compile (.trans (.var "x"))`가 `[.load "x", .transpose]`가 되는 식 $`e=T(x)`로 두 시뮬레이션 방향을 모두 시험해 보자. 정방향 시뮬레이션(모든 소스 평가 결과를 만들어 내는 대상 실행이 *적어도 하나* 존재함)은 `GlitchRun`에서도 모든 식에 대해 성립한다. `glitch_forward`가 `honest` 갈래를 골라 정리 7.2(`compile_stack`)를 그대로 쓰기 때문이다. 반면 역방향 시뮬레이션(완료된 *모든* 대상 실행이 정당한 소스 결과에서 비롯됨)은 `GlitchRun`에서 *반례*로 깨진다. $`T(x)`에서 `skipTrans` 갈래는 *모양*이 $`2\times 3`인 `.ok [A]`를 내놓지만, 소스 `eval ρA (.trans (.var "x"))`의 유일한 결과는 모양이 $`3\times 2`인 `.ok (transpose A)`이기 때문이다. `run`은 둘째 갈래가 없는 결정적 함수였기에 `compile_ok_source`가 `compile_stack`을 곧장 거꾸로 읽을 수 있었다. 9장은 작은걸음 결정성(`MStar.final_unique`)을 증명하고, 10장은 그 결정성을 다리 삼아 관계형 기계 의미론에서도 똑같은 역방향 보장을 이끌어 낸다.

:::table +header
*
  * 시뮬레이션 방향
  * $`ρ_A`의 $`e = T(x)`에 대해 묻는 질문
  * 두 갈래 `GlitchRun`
  * 결정적 `run`
*
  * 정방향 (소스 $`\Longrightarrow` 대상)
  * `.ok (transpose A)`($`3\times 2`)에 대응하는 대상 실행이 존재하는가?
  * `honest` 갈래로 성립 (`.ok [transpose A]`)
  * 성립 (`compile_stack`)
*
  * 역방향 (대상 $`\Longrightarrow` 소스)
  * *모든* 대상 실행이 `eval ρA (T(x))`와 일치하는가?
  * `skipTrans` 갈래 때문에 실패 (`.ok [A]`, $`2\times 3`)
  * 성립 (`compile_ok_source`, 결과 유일성)
:::

```lean -keep
inductive GlitchRun (ρ : Env) : List Instr → Stack → Except VMError Stack → Prop where
  | honest (code : List Instr) (s : Stack) :
      GlitchRun ρ code s (run ρ code s)
  | skipTrans (p : List Instr) (s : Stack) :
      GlitchRun ρ (p ++ [.transpose]) s (run ρ p s)

theorem glitch_forward (ρ : Env) (e : Expr) (s : Stack) :
    GlitchRun ρ (compile e) s
      (match eval ρ e with
       | .ok m => .ok (m :: s)
       | .error d => .error (.eval d)) := by
  rw [← compile_stack ρ e s]
  exact .honest (compile e) s

theorem glitch_bogus_run :
    GlitchRun ρA (compile (.trans (.var "x"))) [] (.ok [A]) :=
  .skipTrans [.load "x"] []

theorem glitch_backward_fails :
    ∃ out, GlitchRun ρA (compile (.trans (.var "x"))) [] out ∧
      out ≠ (match eval ρA (.trans (.var "x")) with
             | .ok m => .ok [m]
             | .error d => .error (.eval d)) := by
  refine ⟨.ok [A], glitch_bogus_run, ?_⟩
  intro h
  have hobs := congrArg observeStack h
  revert hobs
  decide
```

## 생성 코드의 길이
%%%
tag := "code-length"
%%%

식의 마디 하나는 정확히 명령 하나가 된다. 잎은 $`\mathrm{push}`나 $`\mathrm{load}`, $`T`는 $`\mathrm{transpose}`, $`+`는 $`\mathrm{add}`가 된다. 그래서 $`G(e)`의 길이는 §5.5.3이 재작성의 한계를 잡는 데 쓴 마디 수 $`\mathrm{size}(e)`다. $`G(E)`는 명령 다섯 개, $`G(\mathrm{opt}(E))`는 세 개로, $`E`와 $`\mathrm{opt}(E)`의 크기와 같다.

```lean (name := codeLength)
#guard (compile bigE).length == 5 && size bigE == 5
#guard (compile (opt bigE)).length == 3 && size (opt bigE) == 3
#guard (rightFirst bigE).length == 5
```

명령 수는 시간에 대해 아무것도 말하지 않는다. 여기서는 명령에 비용을 주는 정의가 없으므로, 최적화가 $`E`에서 줄인 명령 두 개는 길이에 관한 사실일 뿐이다. 명령 수로는 §7.5의 실수도 잡지 못한다. `rightFirst`는 같은 명령을 다른 순서로 내기 때문이다. 과제 [C07-LENGTH](chapter-07/index.html#C07-LENGTH)가 두 길이를 모든 식에 대해 `omega`로 증명한다.

# 요약
%%%
tag := "ch07-summary"
number := false
%%%

이 장의 번호 붙은 정의와 결과:

:::table +header
*
  * 번호
  * 진술
  * Lean 이름
*
  * 정의 7.1
  * $`G(⟨m⟩)=[\mathrm{push}\ m]`, $`G(x)=[\mathrm{load}\ x]`, $`G(T(e))=G(e)++[\mathrm{transpose}]`, $`G(l+r)=G(l)++G(r)++[\mathrm{add}]`.
  * `compile`
*
  * 정리 7.2
  * 모든 시작 스택 $`s`에서 $`G(e)`는 $`e`가 $`\mathrm{ok}(m)`이면 $`\mathrm{ok}(m::s)`를, $`e`가 $`\mathrm{error}(d)`이면 $`\mathrm{error}(\mathrm{eval}(d))`를 낸다.
  * `compile_stack`
*
  * 따름정리 7.3
  * 생성 코드는 $`\mathrm{stackUnderflow}(n)`으로 끝나지 않는다.
  * `compile_no_underflow`
*
  * 정리 7.4
  * $`e`가 $`\mathrm{ok}(m)`이면 $`G(\mathrm{opt}(e))++k`는 $`m::s`를 $`k`에 넘기고, $`e`가 $`\mathrm{error}(d)`이면 $`k`를 실행하지 않고 $`\mathrm{error}(\mathrm{eval}(d))`를 낸다.
  * `optimized_after`
*
  * 명제 7.5
  * 오른쪽 먼저 번역 $`G'`는 정리 7.2의 등식을 만족하지 않는다.
  * `rightFirst`, `rightFirst_wrong`
:::

중심 정리는 `propext`에만 기댄다. Lean 핵심의 표준 공리이고, 5장의 `opt_equiv`도 이 공리를 쓴다. 이 장은 새 공리를 더하지 않는다.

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

이 장의 Lean 구성 요소를 절 순서로 적는다. 마지막 열은 그 구성 요소가 이 장에서 처음 나오는지, 앞 장의 것을 새로 응용하는지를 적는다.

:::table +header
*
  * 구성 요소
  * 하는 일
  * 상태
*
  * 정리 진술 안의 `match … with`
  * 결론이 계산한 값의 생성자에 따라 갈리게 한다. 진술마다 보조 함수가 따로 생기므로, 다른 파일에서는 `rw` 뒤에 `rfl`이 필요할 수 있다.
  * 새로 나옴
*
  * `List.append_assoc`
  * `(p ++ q) ++ r = p ++ (q ++ r)`. 정리 6.3이 자를 수 있게 이음매를 옮긴다.
  * 새로 나옴
*
  * `t₁ <;> t₂`
  * `t₁`이 남긴 모든 목표에 `t₂`를 실행한다.
  * 새로 나옴
*
  * `calc`
  * 줄마다 근거를 단 등식의 사슬을 쓴다. `_`는 윗줄의 우변이다.
  * 새로 나옴
*
  * `subst h`, `congr 2`, `funext i j`
  * 등식으로 변수를 없앤다. 생성자를 적용한 두 값의 등식을 인자의 등식으로 줄인다. 두 함수가 모든 점에서 같음을 보여 함수의 등식을 얻는다.
  * 본문에서는 `addMatrices_swap`(§7.5)에서 처음. C02-SWAP 풀이가 `funext`를 언급했다
*
  * `cases he : eval ρ e with`
  * 계산한 결과로 경우를 나누고 가지마다 그 등식을 남긴다.
  * 3장, §7.5와 §7.6.3에서 응용
*
  * `congrArg f h`, `revert h`
  * 등식의 양변에 `f`를 적용한다. `decide`가 함의를 계산하도록 가정을 목표로 되돌린다.
  * 새로 나옴
*
  * `omega`와 함께 쓰는 `List.length_append`
  * 이어 붙인 목록의 길이를 합으로 바꾸고, `omega`가 그 합을 귀납가정과 묶는다.
  * `omega`는 0장, C07-LENGTH(§7.6.4)에서 응용
:::

이 장의 실습 문제는 [연습](chapter-07/index.html#ch07-exercises)과 [과제](chapter-07/index.html#ch07-homework) 절에 있다.

::::proofExercise "칠판 종합 연습 — 스택 꼭대기 교환 명령을 추가해도 왜 오른쪽 우선 번역을 살릴 수 없는가"
§7.5의 `rightFirst (.add l r) = rightFirst r ++ rightFirst l ++ [.add]`는 두 가지를 한꺼번에 바꿨다. `r`을 먼저 실행했고 `.add` 직전 스택의 두 피연산자 자리도 뒤집었다. 만약 스택 기계에 꼭대기 두 행렬의 자리를 바꾸는 명령 `swapTop` (`b :: a :: rest ↦ a :: b :: rest`)을 추가해 `rightSwap (.add l r) = rightSwap r ++ rightSwap l ++ [.swapTop, .add]`를 정의했다고 하자. `rightSwap`은 환경 $`\rho_D`의 $`E`에서 `compile`과 일치하는가? 환경 $`\rho_A`의 `competing`에서도 정리 7.2 정확성을 만족하는가?

1. 환경 $`\rho_D`에서 $`E = T(T(x + \langle B \rangle))`의 두 잎 `x`와 `⟨B⟩`는 모두 성공하므로, `rightSwap`은 `B`를 올린 뒤 `D`를 올려 `[D, B]`를 만들고 `swapTop`이 이를 `[B, D]`로 되돌린 다음 `.add`가 `addMatrices D B`를 호출해 `.shapeMismatch (3, 1) (2, 3)`을 낸다. 즉 `E` 하나만으로는 *더 이상 이 결함을 잡아내지 못한다*!
2. 그러나 환경 $`\rho_A`에서 `competing` $`= (x + y) + (T(x) + y)`를 실행하면, `rightSwap`은 오른쪽 자식 `T(x) + y`의 명령열을 *먼저* 실행하므로 `x + y`나 바깥의 `swapTop`에 도달하기도 전에 `.shapeMismatch (3, 2) (3, 1)` 오류로 멈춘다! 소스 `eval ρA competing`의 첫 오류는 `.shapeMismatch (2, 3) (3, 1)`이므로 `rightSwap` 역시 정리 7.2의 반례가 된다.
::::

# 더 읽을거리
%%%
tag := "ch07-further"
number := false
%%%

* Xavier Leroy, [_The Formal Verification of Compilers_](https://xavierleroy.org/courses/DSSS-2017/slides.pdf), 강의 슬라이드, DeepSpec Summer School, 2017, 슬라이드 25–26 “Compilation of arithmetic expressions”와 슬라이드 36–40(“First verifications”부터 “Historical note”까지). 스택 기계를 위한 산술식의 같은 번역, 그 증명에 필요한 일반화, 처음 출판된 컴파일러 증명(McCarthy와 Painter, 1967)을 다룬다.
* Tobias Nipkow, Gerwin Klein, [_Concrete Semantics with Isabelle/HOL_](https://concrete-semantics.org/), Springer, 2014, §3.3 “Stack Machine and Compilation”. 컴파일러 `comp`와, `comp a`를 어떤 스택에서 실행해도 `a`의 값을 올린다는 보조정리를 명령 목록의 이어 붙이기에 관한 보조정리로 증명한다.
* Xavier Leroy, “Formal verification of a realistic compiler”, _Communications of the ACM_ 52(7), 2009, 107–115쪽. 앞·뒤 시뮬레이션으로 정확성을 증명한 C 컴파일러 CompCert.
* Anne Baanen, Alexander Bentkamp, Jasmin Blanchette, Xavier Généreux, Johannes Hölzl, Jannis Limperg, [_The Hitchhiker's Guide to Logical Verification_](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf), 2026 데스크톱판, §5.7 “Lists”와 §9.4 “Properties of the Big-Step Semantics”. 둘째 인자 모두에 대해 성립하게 만든 귀납가정, 그리고 의미론이 허용하는 것을 바꾸는 잘못 쓴 규칙.

# 연습
%%%
tag := "ch07-exercises"
number := false
%%%

생성 코드를 손으로 실행하고, 본문의 번역을 쓰는 짧은 Lean 증명을 하는 문제다. 관찰 값을 채우기 전에 스택을 종이에 그린다. 시작 파일을 복사하고 확인 명령을 실행하는 방법은 [1장 연습](chapter-01/index.html#ch01-exercises) 첫머리에 있다.

## C07-PREDICT · 세 저장 스택 ★
%%%
tag := "C07-PREDICT"
%%%

$`x=A`인 환경에서 호출자는 최적화한 $`E`의 코드 뒤에 $`\mathrm{add}`를 붙인다. 생성 코드가 끝나면 스택 꼭대기에 $`S`가 있고, 그 아래는 호출자가 저장한 스택이다. 세 저장 스택 $`[A]`, $`[]`, $`[D]`에 대해 먼저 최종 관찰을 종이에 예측한 뒤 `savedA`, `savedNone`, `savedD`를 채운다. 어느 경우든 생성 코드는 성공하므로(정리 7.2), 실패는 후속 $`\mathrm{add}`에서 온다.

다음으로 `predict_same`의 오른쪽은 같은 코드를 $`x=D`와 빈 저장 스택으로 실행한다. 두 실행의 관찰이 같음을 확인한다. 각 오류를 생성 코드의 $`\mathrm{add}`가 냈는지 후속 코드의 $`\mathrm{add}`가 냈는지 종이에 적는다.

```
cp -n exercises/07/C07-PREDICT.lean MyC07Predict.lean
python3 check_exercise.py C07-PREDICT MyC07Predict.lean
```

힌트: 세 경우 모두 후속 $`\mathrm{add}`는 꼭대기의 $`S`를 오른쪽 피연산자로, 그 아래 값을 왼쪽 피연산자로 읽는다. 값을 채우면 `decide`가 각 등식을 계산으로 확인한다.

[풀이 ↓](chapter-07/index.html#sol-C07-PREDICT)

## C07-RESUME · 후속 코드를 잃은 구현 ★★
%%%
tag := "C07-RESUME"
%%%

`buggy`는 최적화한 식의 코드 뒤에 전치를 붙이지만, 호출자가 준 `k`를 버린다. 먼저 $`e=⟨D⟩`, $`s=[]`, $`k=[\mathrm{add}]`에서 `buggy`가 실제로 내는 결과(`buggyResult`)와 $`k`까지 실행했을 때 기대하는 결과(`expectedResult`)를 채운다. 다음으로 두 명령열이 다름을 등식의 부정으로 보인다(`buggy_code_differs`). 끝으로 `program`을 고치고, 그 명령열에 관한 등식 `program_code`와 실행에 관한 등식 `resume`을 증명한다.

```
cp -n exercises/07/C07-RESUME.lean MyC07Resume.lean
python3 check_exercise.py C07-RESUME MyC07Resume.lean
```

힌트: `program_code`의 우변을 읽으면 $`k` 전체가 전치 뒤에 온다. `resume`에서는 `program`을 펼치고, 정리 7.4(`optimized_after`)를 후속 코드 `.transpose :: k`에 쓴 뒤 `h`로 고쳐 쓴다. 실행 한 걸음이 남는다.

[풀이 ↓](chapter-07/index.html#sol-C07-RESUME)

## C07-RIGHT · 오른쪽 코드가 시작하는 곳 ★
%%%
tag := "C07-RIGHT"
%%%

§7.2의 $`\mathrm{nested}=⟨B⟩+(x+⟨B⟩)`를 $`x=A`로 시작 스택 $`[D]`에서 실행한다. 오른쪽 피연산자의 코드가 시작하기 직전의 스택을 `beforeRight`에, 최종 스택을 `finalNested`에 채운다. 그다음 정리 7.2로, 어떤 시작 스택에서든 생성 코드가 그 위에 정확히 값 하나를 올림을 보인다(`nested_pushes_one`).

```
cp -n exercises/07/C07-RIGHT.lean MyC07Right.lean
python3 check_exercise.py C07-RIGHT MyC07Right.lean
```

힌트: `rw [compile_stack]` 뒤에 `eval ρA nested`가 계산되면 `match`가 성공 가지로 줄어든다. 그 값이 존재 진술의 증인이다.

[풀이 ↓](chapter-07/index.html#sol-C07-RIGHT)

## C07-ORDER · 덧셈 하나로 본 `rightFirst` ★
%%%
tag := "C07-ORDER"
%%%

$`x+⟨B⟩`에는 덧셈이 하나뿐이다. $`x=D`와 빈 스택에서 두 번역의 결과를 `leftFirstError`와 `rightFirstError`에 채운다. 그 차이를 낳는 것이 §7.5의 두 변화 가운데 어느 것인지 종이에 적는다. 먼저 번역하는 자식인가, $`\mathrm{add}`가 피연산자를 읽는 순서인가?

```
cp -n exercises/07/C07-ORDER.lean MyC07Order.lean
python3 check_exercise.py C07-ORDER MyC07Order.lean
```

힌트: $`ρ_D`에서는 $`x`와 $`⟨B⟩`가 모두 값을 내므로, 먼저 번역하는 자식은 첫 오류를 바꿀 수 없다. 두 코드에서 $`\mathrm{add}` 직전의 스택을 그려 본다.

[풀이 ↓](chapter-07/index.html#sol-C07-ORDER)

# 과제
%%%
tag := "ch07-homework"
number := false
%%%

C07-PLAIN 과제와 C07-REJECT 과제는 본문의 번역에 대해 정리 7.4의 변형을 증명하고, C07-LENGTH 과제는 5장의 `size`로 그 명령 수를 센다. C07-SCALE 과제는 소스와 번역에 스칼라곱을 더하고, 그 코드를 6장 과제의 확장 기계에서 실행한다. 시작 파일의 복사와 확인은 연습과 같다.

## C07-PLAIN · 최적화 없는 정리 7.4 ★★
%%%
tag := "C07-PLAIN"
%%%

정리 7.4의 `calc`에서 정리 5.3을 쓰는 셋째 줄을 빼면 최적화하지 않은 코드에 대한 같은 정리가 된다. 정리 6.3과 7.2만 써서 `calc`로 `compile_after`를 증명한다.

```
cp -n exercises/07/C07-PLAIN.lean MyC07Plain.lean
python3 check_exercise.py C07-PLAIN MyC07Plain.lean
```

힌트: `opt`를 뺀 채 §7.4의 `calc`를 따른다. `rw [compile_stack]` 뒤에 두 변이 똑같아 보이는데도 목표가 남으면, §7.4에서 `match`의 보조 함수를 다룬 문단을 다시 읽는다.

[풀이 ↓](chapter-07/index.html#sol-C07-PLAIN)

## C07-REJECT · 준비 코드 뒤의 소스 오류 ★★
%%%
tag := "C07-REJECT"
%%%

호출자는 준비 코드 `setup`, 최적화한 식의 코드, 후속 코드 `k`를 이 순서로 놓는다. `setup`이 성공해 스택 `prepared`를 남긴다고 가정한다(`ready`). 소스가 실패하면 전체 실행이 그 소스 오류를 냄을 증명한다(`reject`). 첫 목표에 바로 `rw [optimized_after]`를 쓰면 실패한다. `run`이 먼저 실행하는 코드가 무엇인지 보고, 정리 6.3과 정리 7.4가 각각 어디에 필요한지 표시한다. 그다음 $`x=D`, 준비 코드 $`[\mathrm{transpose}]`, 빈 시작 스택으로 `ready`가 없으면 같은 결론이 거짓임을 보인다(`ready_needed`).

```
cp -n exercises/07/C07-REJECT.lean MyC07Reject.lean
python3 check_exercise.py C07-REJECT MyC07Reject.lean
```

힌트: 정리 6.3(`run_append`)으로 `setup`과 나머지를 자르고 `ready`로 고쳐 쓰면, 나머지는 `prepared`에서 시작한다. `ready_needed`는 §7.5의 `rightFirst_wrong`을 따른다. 가정을 입력 하나에 적용하고, `congrArg observeStack`으로 비교한 뒤 `revert`와 `decide`를 쓴다.

[풀이 ↓](chapter-07/index.html#sol-C07-REJECT)

## C07-SCALE · 스칼라곱의 번역 ★★★
%%%
tag := "C07-SCALE"
%%%

이 과제는 정수 배율 $`a`의 $`a·e`를 소스와 번역에 더한다. 확장한 소스 `SExpr`와 `seval`은 2장에서, 순회 `sopt`는 5장에서, `ScaleInstr`, `stepScale`, `runScale`은 6장 과제에서 온다. 두 사실은 앞 과제의 결과다. 하나는 정리 6.3의 확장([C06-APPEND](chapter-06/index.html#C06-APPEND))이고, 다른 하나는 [C05-SCALE](chapter-05/index.html#C05-SCALE)의 `swalk_value`에서 나오는 `sopt`의 값 보존이다. 시작 파일은 이 둘을 명제 `ScaleAppend`와 `SoptPreserves`로 적어 가정으로 받는다. 풀이는 둘 다 증명하므로, 확장한 정리는 끝내 가정 없이 성립한다.

먼저 `scompile`의 새 절 $`G(a·e)=G(e)++[\mathrm{scale}\ a]`를 채운다. 나머지 네 절은 정의 7.1의 것이고 명령마다 `base`로 감싼다. 다음으로 정리 7.2의 새 가지 `scompile_stack`을 자식이 실패하는 경우와 성공하는 경우로 나누어 증명한다. 그다음 정리 7.4의 확장 `soptimized_after`를 새 귀납 없이 얻고, `calc`의 줄마다 어떤 정리를 쓰는지 적는다. 끝으로 $`x=D`에서 $`0·(x+⟨B⟩)`의 코드가 내는 결과를 `observeStack`으로 읽어 `zeroOnD`에 채운다. 이 결과가 무조건 영행렬을 내는 계산과 어느 규칙에서 갈리는지 한 문장으로 적는다.

```
cp -n exercises/07/C07-SCALE.lean MyC07Scale.lean
python3 check_exercise.py C07-SCALE MyC07Scale.lean
```

힌트: 새 가지는 전치 가지와 꼴이 같다. `append`로 자르고, 자식의 귀납가정을 같은 스택 `s`에서 쓴 뒤 `seval ρ c`로 나눈다. 가정 `append`와 `preserve`는 `rw [append]`처럼 정리 이름 자리에 쓰고, `rw [scompile_stack append]`는 `match`가 같은 파일에서 오므로 `calc`의 그 줄을 혼자 닫는다.

[풀이 ↓](chapter-07/index.html#sol-C07-SCALE)

## C07-LENGTH · 생성 코드의 길이 ★★
%%%
tag := "C07-LENGTH"
%%%

§7.6.4는 생성 코드의 명령 수를 셌다. §5.5.3의 `size`로 그 수를 모든 식에 대해 증명한다.

1. `compile`의 코드는 식의 마디 수만큼 명령을 가진다(`compile_length`).
1. `rightFirst`의 코드도 그렇다(`rightFirst_length`).
1. 종이에: $`E`의 코드는 명령 다섯 개, $`\mathrm{opt}(E)`의 코드는 세 개다. 그 차이는 $`E`의 어느 마디에서 오는가? 두 길이가 어느 번역이 옳은지에 대해 아무것도 말하지 않는 이유는 무엇인가?

```
cp -n exercises/07/C07-LENGTH.lean MyC07Length.lean
python3 check_exercise.py C07-LENGTH MyC07Length.lean
```

힌트: 식에 대한 귀납을 쓴다. 잎 경우는 `rfl`이다. 나머지 경우에서는 `simp only [compile, size, List.length_append, List.length_singleton]`이 목표를 합 사이의 등식으로 바꾸고(둘째 정리에서는 `compile` 대신 `rightFirst`), `omega`가 귀납가정으로 그 등식을 닫는다.

[풀이 ↓](chapter-07/index.html#sol-C07-LENGTH)

# 풀이
%%%
tag := "ch07-solutions"
number := false
%%%

각 풀이의 Lean 블록은 시작 파일의 `sorry`를 채운다. 시작 파일 첫머리의 `import`와 `open` 줄 뒤에 두면 확인 명령을 통과한다.

## C07-PREDICT
%%%
tag := "sol-C07-PREDICT"
%%%

저장 스택 $`[A]`에서 후속 $`\mathrm{add}`는 아래의 $`A`를 왼쪽, 위의 $`S`를 오른쪽으로 더해 $`A+S`를 남긴다. 첫 행은 $`−2−1`, $`−1+0`, $`0+1`이므로 $`A+S=[[−3,−1,1],[3,5,7]]`이다. 빈 저장 스택에서는 $`S` 하나뿐이라 $`\mathrm{add}`가 두 값을 꺼내지 못한다. 저장 스택 $`[D]`에서는 왼쪽 $`D`(3×1)와 오른쪽 $`S`(2×3)의 모양이 다르다. `predict_same`의 두 오류는 관찰이 같지만 낸 명령이 다르다.

그 등식 좌변의 오류는 후속 $`\mathrm{add}`가 낸다. 생성 코드의 $`\mathrm{add}`는 $`A`와 $`B`를 더해 성공했다. 우변에서는 생성 코드의 $`\mathrm{add}`가 $`D`와 $`B`를 더하다 실패하고, 후속 $`\mathrm{add}`는 실행되지 않는다. 관찰 값만으로는 어느 명령의 오류인지 알 수 없다. 정리 7.4는 실행을 두 부분으로 나눠 이를 구별한다.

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

`buggy`는 $`D`를 올려 전치한 $`τ(D)`(1×3) 하나를 남기고 끝난다. $`k`까지 실행하면 $`\mathrm{add}`가 $`τ(D)` 하나 위에서 실행되어 $`\mathrm{stackUnderflow}(2)`로 실패한다. 두 명령열은 $`[\mathrm{push}\ D,\ \mathrm{transpose}]`와 $`[\mathrm{push}\ D,\ \mathrm{transpose},\ \mathrm{add}]`이고 셋째 칸에서 갈린다. `resume`은 정리 7.4를 후속 코드 `.transpose :: k`에 쓰고, 소스가 $`m`으로 성공한다는 가정을 대입한다. 남는 `run ρ (.transpose :: k) (m :: s)`는 한 걸음 실행이므로 정의대로 계산된다.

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

`calc`의 첫 줄은 정리 6.3, 둘째 줄은 정리 7.2다. 셋째 줄은 소스의 결과로 나눠 $`>>=`를 계산한다. 학습자 파일은 정리 7.2와 다른 파일이므로 둘째 줄의 두 `match`가 서로 다른 보조 함수가 되고, `rw [compile_stack]` 뒤에 `rfl`이 한 번 더 필요하다. 이 장처럼 같은 파일에서는 `rw`만으로 목표가 닫히고 남은 목표가 없으므로 `rfl`을 따로 쓰면 오류가 난다. 아래 풀이의 `<;> rfl`은 `rw`가 남긴 목표에만 `rfl`을 쓰므로 두 경우에 모두 맞는다.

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

맨 먼저 실행하는 코드는 `setup`이다. 정리 6.3으로 `setup`과 나머지를 자르고, `ready`로 `setup`의 결과를 대입한다. 남는 실행은 `prepared`에서 시작하는 `compile (opt e) ++ k`이고, 정리 7.4와 `h`가 소스 오류를 준다. `ready_needed`에서 $`E`는 $`ρ_D`에서 $`\mathrm{mismatch}(3×1,\,2×3)`로 실패하지만, 준비 코드 $`\mathrm{transpose}`가 빈 스택에서 먼저 실패한다.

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

새 절은 자식의 코드가 값을 올린 뒤 그 값 하나에 배율을 곱한다. 정리 7.2의 새 가지는 `append`로 자식 코드와 $`[\mathrm{scale}\ a]`를 자르고, 자식의 귀납가정을 같은 스택 $`s`에서 쓴다. 자식이 실패하면 $`>>=`가 오류를 그대로 넘긴다. 성공하면 $`m::s` 위에서 $`\mathrm{scale}\ a`가 한 걸음 실행된다.

정리 7.4의 확장은 첫 줄이 정리 6.3의 확장(`append`), 둘째 줄이 정리 7.2의 확장(`scompile_stack`), 셋째 줄이 `sopt`의 값 보존(`preserve`)을 쓴다. 배율 0의 코드는 자식의 덧셈이 먼저 실패해 $`\mathrm{mismatch}(3×1,\,2×3)`을 낸다. $`\mathrm{scale}\ 0`은 자식 코드가 성공해 값을 올린 뒤에만 실행되기 때문이다. 무조건 영행렬을 내는 계산은 3장의 스칼라곱 오류 규칙(자식의 오류를 전달)과 어긋난다.

마지막 세 정리가 두 가정을 채운다. `scale_append_holds`는 [C06-APPEND](chapter-06/index.html#C06-APPEND)의 귀납을 되풀이하고, `sopt_preserves`는 `scancel`의 국소 법칙을 먼저 증명한 뒤 [C05-SCALE](chapter-05/index.html#C05-SCALE)의 `swalk_value`처럼 구조적 귀납으로 보존을 증명한다. 두 정리가 있으면 `soptimized_after_closed`가 가정 없이 성립한다.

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

## C07-LENGTH
%%%
tag := "sol-C07-LENGTH"
%%%

잎은 명령 하나를 내고 크기가 1이므로 두 잎 경우는 `rfl`이다. $`T(c)`의 코드는 $`c`의 코드 뒤에 명령 하나를 붙이고, 크기는 $`c`의 크기보다 1 크다. $`l+r`에서 `compile`은 $`l`의 코드를, `rightFirst`는 $`r`의 코드를 먼저 놓지만, 두 경우 모두 길이는 두 길이의 합보다 1 크다. `omega`가 귀납가정으로 이 등식을 닫고, `rightFirst`에서는 합의 순서도 바로잡는다. 종이 문제의 답으로, 최적화가 지운 $`E`의 전치 두 개가 빠진 명령 두 개다. 두 번역은 길이가 같으므로, 길이로는 옳은 번역과 §7.5의 바꾼 번역을 가를 수 없다.

```lean -keep
theorem compile_length (e : Expr) : (compile e).length = size e := by
  induction e with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    simp only [compile, size, List.length_append, List.length_singleton]
    omega
  | add l r ihL ihR =>
    simp only [compile, size, List.length_append, List.length_singleton]
    omega

theorem rightFirst_length (e : Expr) : (rightFirst e).length = size e := by
  induction e with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    simp only [rightFirst, size, List.length_append, List.length_singleton]
    omega
  | add l r ihL ihR =>
    simp only [rightFirst, size, List.length_append, List.length_singleton]
    omega
```

```lean -show
end Chapter07
```
