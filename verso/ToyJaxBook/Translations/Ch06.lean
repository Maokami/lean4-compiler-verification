-- English SHA-256: c168f3241c5d32c6dd59c5413f0b44ee7dc28bf43d6a074565daf9a2a48765e5
-- Terminology SHA-256: 4504fa9a57d313d6b76841da66a4e274718343c73e4c4199a2cd8939ec36ac7e
import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Translations.Ch05

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "스택 기계와 명령열" =>
%%%
tag := "ch06"
file := "chapter-06"
%%%

:::chapterGuide
*이 장에서.* 스택 기계와 한 걸음 전이를 정의하고, 비어 있지 않은 스택 위에서 명령열을 추적한 뒤 시작 스택을 일반화해 순차 실행 정리 `run_append`를 증명한다.

*선수 지식.* 4장의 식과 의미 동치, 그리고 목록에 대한 기초 귀납.

*이어지는 내용.* 7장은 코드 생성 함수 `compile`을 정의하고 최적화와 후속 코드를 포함한 종단 간 정확성을 증명한다.
:::

*Lean 4* · [ToyJaxBook.Core.Ch06](lean/Ch06.html) (스택 기계와 실행) · [전체 Lean 소스](lean/index.html)

5장에서 $`E=T(T(x+⟨B⟩))`를 $`x+⟨B⟩`로 접었다. 정리 5.3으로 접기 전과 뒤의 값과 첫 오류가 같음을 알았다. 식을 읽던 평가기는 덧셈의 왼쪽에서 $`x`의 값을 구하고, 그 값을 가진 채 오른쪽으로 내려가 $`B`를 읽었다. 평가기가 나무를 오르내리는 계산기라면, 이 장의 기계는 한 줄씩 읽고 계산 도중의 값을 책상 위에 차곡차곡 쌓는 계산기다. $`x`를 읽은 뒤 다음 줄로 넘어가면 그 값은 어디에 있을까? 덧셈을 끝낸 다음 줄은 무엇을 받아야 할까? 이 두 질문에 답하려면, 우선 기계가 명령 하나를 실행할 때 어떤 값을 꺼내고 무엇을 남기는지 정해야 한다.

이 장은 제2부를 연다. 지금까지는 소스 언어인 식 하나만 다뤘다면, 이제 식을 옮겨 갈 목표 언어인 기계 명령열을 만든다. 이 장을 마치면 행렬을 쌓는 스택 기계의 실행을 종이 규칙과 Lean 함수로 정의해 명령열이 남기는 스택이나 오류를 예측하고, 명령열을 둘로 나누어 차례로 실행해도 결과가 같다는 순차 실행 정리를 시작 스택을 일반화한 귀납으로 증명할 수 있다.

```lean -show
namespace Chapter06

open Chapter01 (Matrix transpose transpose_twice view scaleMatrix)
open Chapter02 (Env EvalError addMatrices observe)
open Chapter04 (A B D ρA ρD sumExpr bigE)
```

# 중간값은 어디에 남는가
%%%
tag := "intermediate-values"
%%%

접은 식 $`x+⟨B⟩`를 세 줄로 옮겨 보자. 첫 줄 `load x`는 환경에서 $`x`의 값을 읽는다. 둘째 줄 `push B`는 명령 자체에 든 $`B`를 꺼낸다. 이 두 줄은 각각 행렬 하나를 스택에 올린다. 빈 스택에서 $`x`의 값 $`A`를 올리고 그 위에 $`B`를 올리면, 셋째 줄 `add`가 시작될 때 $`B`가 맨 위, $`A`가 바로 아래에 있다. 셋째 줄은 두 값을 꺼내 합을 그 자리에 놓는다. 기계는 지금 읽는 줄과 스택만으로 덧셈의 두 피연산자를 찾을 수 있다. Leroy의 컴파일러 검증 강의도 명령을 한 줄씩 읽고 계산 중간의 정수를 스택에 둔다. 이 장에서는 같은 방식으로 행렬을 쌓고, 덧셈에서 모양 오류가 날 수 있게 한다. [Leroy, _The Formal Verification of Compilers_, 슬라이드 19–23](https://xavierleroy.org/courses/DSSS-2017/slides.pdf#page=25)

스택은 꼭대기부터 목록으로 적는다. $`[]`는 빈 스택이고, $`m::s`는 이미 있는 스택 $`s`의 꼭대기에 $`m`을 얹은 스택이다. 앞에서 얻은 스택 $`B::A::[]`는 $`[B,A]`로도 쓴다. 이 스택에 `add`를 실행할 때 $`A`가 왼쪽이고 $`B`가 오른쪽이다. 소스가 왼쪽 값 $`A`를 먼저 구했고, 더 늦게 얻은 오른쪽 값 $`B`가 그 위에 놓였기 때문이다. 이 약속은 오류에서도 드러난다. 2장의 덧셈은 모양이 다를 때 왼쪽 모양을 먼저 적었다. 기계가 같은 오류를 내려면 꼭대기부터 꺼내되, 아래에서 꺼낸 값을 `addMatrices`의 첫 번째 인수로 넘겨야 한다.

4장에 나온 행렬을 그대로 쓴다. $`ρ_A`와 $`ρ_D`에서 달라지는 값은 $`x` 하나다. $`ρ_A`는 $`x`에 $`A`를, $`ρ_D`는 $`x`에 $`D`를 주고, 다른 이름에는 두 환경 모두 $`D`를 준다. `load`가 이름을 읽는 환경은 정의 3.1의 환경과 같다. 모든 이름에 값이 있으므로 이름 조회는 항상 성공하고, 명령이 환경을 수정하는 일도 없다.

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

이제 책상 위에 $`D` 한 장을 두고 시작하자. 두 줄을 읽은 뒤에는 $`[B,A,D]`가 된다. `add`는 그중 위의 두 장을 꺼내 각 좌표에서 $`A[i,j]+1`을 계산한다. 첫째 행은 $`[−2+1,−1+1,0+1]=[−1,0,1]`이고, 둘째 행은 $`[1+1,2+1,3+1]=[2,3,4]`다. 합 $`S`를 얹으면 $`[S,D]`가 된다. 세 줄을 실행하는 동안 시작 스택의 $`D`는 처음 올린 값 $`A`보다 아래에 있었다. 그래서 이 실행에서 `add`의 손이 $`D`까지 닿지 않았다. 시작 스택이 무엇이든 같은 과정을 한 줄에 쓸 수 있다.

`load x`, `push B`, `add` 순서로 $`s → A::s → B::A::s → S::s`.

세 줄을 하나의 명령 목록으로 적자. 명령열 $`[\mathrm{load}\ x,\mathrm{push}\ B,\mathrm{add}]`는 왼쪽 항목부터 읽고, 스택 $`[B,A,D]`에서 왼쪽 항목은 꼭대기라는 약속이다. 명령을 담는 목록과 행렬을 담는 목록은 순서를 적는 방법을 공유한다. 기계가 두 목록을 읽는 까닭은 다르다. 명령열의 머리는 지금 해야 할 일이고, 스택의 머리는 그 일을 하는 데 가장 먼저 꺼낼 수 있는 값이다. 예컨대 `push B`를 읽으면 명령열은 한 줄 짧아지고 스택은 한 칸 길어진다.

원래 식 $`E`에는 합 뒤에 전치가 두 번 더 있다. 스택 기계의 `transpose`는 꼭대기 하나를 행과 열을 맞바꾼 값 $`τ(m)`으로 교체한다. $`[S,D]`를 받는 첫 전치는 $`[τ(S),D]`를 만들고, 그 꼭대기의 세 행은 $`[−1, 2], [0, 3], [1, 4]`다. 둘째 전치는 좌표를 한 번 더 맞바꾸어 $`[S,D]`를 복원한다. 합이 나오기 전에 모양 오류가 났다면 첫 전치가 받을 스택 자체가 없다. 그 사실을 규칙으로 적어 두면, 성공과 오류에서 무엇을 다음 줄에 넘기는지를 한 가지 방법으로 설명할 수 있다.

# 한 명령의 전이와 손 실행
%%%
tag := "instruction-step"
%%%

환경 $`ρ`에서 명령 $`i` 하나를 스택 $`s`에 실행하는 계산을 $`\mathrm{step}\ ρ\ i\ s`라고 쓴다. 결과 $`\mathrm{ok}(t)`는 “명령을 끝냈으며 스택은 이제 $`t`다”로 읽는다. $`\mathrm{error}(d)`는 “명령이 $`d` 때문에 끝까지 가지 못했다”로 읽는다. 성공은 다음 명령에 스택을 주고, 오류는 종료 이유를 준다. 예를 들어 $`ρ_D`에서 `add`가 $`[B,D]`를 받으면 오류의 원인은 두 행렬의 모양이다. 빈 스택에서 같은 명령을 읽으면 꺼낼 행렬이 없으므로 모양을 비교하는 단계에 도달하지 않는다.

*정의 6.1 (한 명령의 전이).* 명령은 `load x`, `push m`, `transpose`, `add`의 네 가지다. 스택은 행렬의 유한 목록이다. 실행 오류는 $`\mathrm{stackUnderflow}(n)` 또는 $`\mathrm{eval}(d)`다. 첫째 오류의 $`n`은 해당 명령이 요구하는 피연산자의 총 개수다. 둘째 오류의 $`d`는 소스의 덧셈이 보고하는 $`\mathrm{mismatch}(p,q)`를 그대로 담는다. 각 명령의 전이는 아래와 같다.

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

덧셈의 두 행렬이 있는 경우를 풀어 읽자. (1) 꼭대기에서 오른쪽 값 $`b`와 왼쪽 값 $`a`를 확보하고, (2) 2장과 같은 함수 `addMatrices a b`로 두 행렬의 모양을 비교한다. (1)이 성립하면 스택 부족은 없지만 (2)에서 실패할 수 있다. 두 축의 길이가 모두 같으면 좌표마다 더한 새 행렬 $`m`을 $`s` 위에 놓는다. 축 하나라도 다르면 덧셈의 오류 $`d`를 얻어 기계 오류의 `eval`에 넣는다. `eval`은 여기서 오류 생성자의 이름이다. 소스 식을 다시 평가하는 호출은 없다.

덧셈 규칙을 스택에 대한 패턴으로도 읽을 수 있다. $`b::a::s`는 스택 전체에 행렬이 정확히 두 개 있다는 뜻이 아니다. 두 칸을 읽고 나머지를 $`s`라 부르므로 세 칸 이상에도 적용된다. $`[D,B,A]`라면 $`b=D`, $`a=B`, $`s=[A]`다. 아래 더 내려가면 서로 더할 수 있는 $`A`와 $`B`가 보이지만, `add`가 받은 두 값은 $`B`와 $`D`다. 이 명령은 스택에서 모양이 맞는 쌍을 골라내는 연산이 아니므로 $`\mathrm{mismatch}(2×3,\,3×1)`이 난다. 값 세 개가 있다는 사실은 부족 여부만 결정한다.

다음 표에서는 세 실행을 한 줄씩 유도한다. 셋째 실행은 `push B`를 빠뜨린 명령열을 빈 스택에서 시작한다. 각 칸의 스택은 그 열의 명령 하나가 성공하고 나서 남긴 스택이다.

:::table +header
*
  * 환경과 명령열
  * `load x` 뒤
  * `push B` 뒤
  * `add`의 결과
*
  * $`ρ_A`, 세 명령
  * $`[A]`
  * $`[B,A]`
  * $`\mathrm{ok}([S])`
*
  * $`ρ_D`, 세 명령
  * $`[D]`
  * $`[B,D]`
  * $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`
*
  * $`ρ_A`, `[load x, add]`
  * $`[A]`
  * 명령 없음
  * $`\mathrm{error}(\mathrm{stackUnderflow}(2))`
:::

첫째 행에 정의 6.1을 적용하면 $`\mathrm{step}\ ρ_A\ (\mathrm{load}\ x)\ []=\mathrm{ok}([A])`이고 $`\mathrm{step}\ ρ_A\ (\mathrm{push}\ B)\ [A]=\mathrm{ok}([B,A])`다. 마지막 줄의 스택을 $`B::A::[]`로 읽으면 덧셈 규칙의 인수가 $`a=A`, $`b=B`로 정해진다. $`A`와 $`B`는 모두 2×3이므로 $`\mathrm{step}\ ρ_A\ \mathrm{add}\ [B,A]=\mathrm{ok}([S])`를 얻는다. 스택을 기호 $`s`에서 시작하면 두 번 올리는 규칙은 $`s`를 그대로 아래에 두고, 마지막 줄만 꼭대기 두 칸을 교체한다. 그래서 첫째 행의 계산은 $`s=[]`라는 선택에 의존하지 않는다.

둘째 행은 $`D`를 읽는 데 성공하고 $`B`도 정상적으로 올린다. 덧셈 규칙에는 왼쪽 $`D`의 행 수 3과 오른쪽 $`B`의 행 수 2가 들어가므로 `addMatrices D B`가 실패한다. 기계는 모양 $`(3×1,\,2×3)`을 순서대로 담은 오류를 반환한다. 정의 3.1에서 $`x+⟨B⟩`가 낸 실패와 원인이 같다. 셋째 행에서는 $`[A]`가 $`b::a::s`와 맞지 않아 `addMatrices`를 호출할 수 없다. 이때 `stackUnderflow 2`의 2는 하나가 부족하다는 계산과 별개로 `add`가 요구하는 총 두 칸을 말한다. 빈 스택에서 `add`를 읽어도 같은 2가 나온다.

행의 수는 같고 열의 수만 다르면 어떤 모양 오류가 날까? $`[τ(S),D]`에서 `add`가 읽는 왼쪽 값 $`D`는 3×1이고 오른쪽 값 $`τ(S)`는 3×2다. `addMatrices`의 정의에서는 행 수가 모두 3이어서 첫 검사를 통과하고, 열 수가 1과 2여서 두 번째 검사에서 $`\mathrm{mismatch}(3×1,\,3×2)`를 돌려준다. 앞서 본 $`[B,D]`에서는 행 수 검사에서 바로 $`\mathrm{mismatch}(3×1,\,2×3)`이 나왔다.

열 수부터 검사하도록 바꿔도 두 입력 각각에서 원래와 같은 오류가 난다. 모양 오류가 담는 것은 왼쪽과 오른쪽 행렬의 모양 전체다. 어느 축을 먼저 검사했는지는 `addMatrices`의 정의에서 알 수 있다. 실행 결과로 구별할 수 있는 것은 `stackUnderflow 2`와 `eval`로 감싼 모양 오류다. 스택에 두 값이 없으면 `add`는 스택 부족을 돌려주고, 두 값을 확보했을 때에만 `addMatrices`를 호출한다.

피연산자 순서가 뒤집힌 기계는 성공 사례 하나를 보고는 가려내기 어렵다. 코드 `[push B, load x, add]`를 $`ρ_A`에서 실행하면 $`[A,B]`에서 $`B+A`를 구한다. 좌표의 정수 덧셈이 교환되므로 합은 여전히 $`S`다. $`ρ_D`에서 같은 코드를 실행하면 $`[D,B]`에서 $`B+D`를 시도하고, 오류가 $`(2×3,\,3×1)`로 바뀐다. 따라서 $`ρ_D`는 두 코드가 같은 실행 결과를 낸다는 주장에 대한 반례다. 원래 코드에 잘못된 전이 `addMatrices right left`를 넣어도 같은 반례가 나온다. 성공에서 합이 같은 이유와 오류에서 순서가 달라지는 이유를 모두 설명해야 피연산자의 약속을 검증할 수 있다.

Lean에서는 네 명령을 `Instr`의 생성자로 쓰고, `Stack`을 행렬 목록에 붙인 이름으로 쓴다. `List Matrix`의 `[]`와 `::`는 종이에서 쓴 빈 스택과 한 칸 올리기에 그대로 대응한다. 같은 목록 타입을 `List Instr`로 쓰면 원소가 명령이 된다. 두 목록의 빈 목록 표기는 같고, Lean은 기대하는 타입에 따라 어느 쪽인지 정한다. `VMError`의 두 생성자는 오류의 원인을 구별한다.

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

정의 6.1의 전이를 함수 `step`으로 옮긴다. `step ρ`는 명령과 스택을 차례로 받는다.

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

덧셈에서 먼저 `right :: left :: rest`를 검사하고, 그 뒤에 나오는 `.add, _`가 남은 경우를 받는다. 두 패턴은 스택이 두 칸 이상일 때 모두 맞을 수 있으므로 순서가 중요하다. 밑줄이 든 행을 먼저 두면 꼭대기에 두 값이 있는 스택도 그 첫 행에 걸린다. 덧셈의 성공·모양 실패 규칙은 하나의 코드 가지에 들어 있다. `mapError VMError.eval`은 실패 원인 $`d`만 `.eval d`로 바꾸고, 성공한 합 $`m`은 그대로 두어 `m :: rest`를 만들 수 있게 한다.

`transpose`의 두 패턴은 서로 겹치지 않는다. $`m::s`와 $`[]`가 스택의 모든 경우다. 순서를 주의해서 읽어야 할 부분은 `add`의 패턴과 인수다. `right :: left :: rest`는 스택에서 꺼내는 순서이고, `addMatrices left right`는 소스에서 더하는 순서다. `step`은 길이에 관계없이 모든 스택을 받는다. 피연산자가 부족하면 스택 부족 오류를 반환한다.

# 명령열의 실행
%%%
tag := "run-sequence"
%%%

정의 6.1로 한 줄의 결과를 얻었다. 이제 $`ρ_A`의 `load x`가 $`[A]`를 남겼다면, 누가 다음 `push B`에 그 스택을 건네는지 정하자. 유한 명령열이 비었으면 바꿀 것이 없어 현재 스택을 성공으로 돌려준다. 명령이 남아 있으면 첫 줄을 실행한다. 그 줄이 성공해야 새 스택으로 나머지 줄을 실행할 수 있다. 현재 줄에서 오류가 나면 명령열 전체의 결과도 바로 그 오류다.

*정의 6.2 (명령열 실행).* $`\mathrm{run}\ ρ\ p\ s`는 환경 $`ρ`를 읽고 시작 스택 $`s`에서 명령열 $`p`를 실행한 결과다. 아래 규칙에서 $`ε`는 빈 명령열 `[]`이고, $`i::p`는 명령 $`i` 하나 뒤에 나머지 명령열 $`p`가 있다는 뜻이다.

$$`\dfrac{}{\mathrm{run}\ ρ\ ε\ s = \mathrm{ok}(s)}\;\textsf{Nil}\qquad \dfrac{\mathrm{step}\ ρ\ i\ s = \mathrm{ok}(t)}{\mathrm{run}\ ρ\ (i::p)\ s = \mathrm{run}\ ρ\ p\ t}\;\textsf{Ok}\qquad \dfrac{\mathrm{step}\ ρ\ i\ s = \mathrm{error}(d)}{\mathrm{run}\ ρ\ (i::p)\ s = \mathrm{error}(d)}\;\textsf{Err}`

*Ok* 규칙의 전제 $`t`는 첫 명령이 정한다. 그 스택이 마지막 스택이라고 할 수 있는 때는 $`p`가 비었거나, $`p`의 실행이 마침 같은 스택을 돌려줄 때다. 예를 들어 `load x` 뒤의 $`[A]`는 `push B`의 시작 스택이고, `push B` 뒤의 $`[B,A]`는 `add`의 시작 스택이다. 끝에 남은 명령이 비어야 *Nil*이 $`[S]`를 최종 결과로 돌려준다. *Err* 규칙에서는 $`p`의 첫 명령이 무엇인지 물을 필요가 없다. 전제가 첫 명령의 오류 하나뿐이고 결론에도 나머지 실행이 없다.

$`ρ_D`에서 원래 $`E`의 다섯 명령을 빈 스택에서 실행해 보자. 두 번 *Ok*를 써서 `[add, transpose, transpose]`와 $`[B,D]`까지 간다. 이제 `add`의 결과는 $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`이므로 *Err*를 쓴다. 이 세 줄의 유도에는 두 `transpose`를 실행하는 단계가 없다. `[load x, add]`를 비어 있는 스택에서 실행하는 유도도 *Err*로 끝난다. 거기서는 한 번의 *Ok* 뒤에 $`[A]`이고, 한 칸으로는 덧셈을 시작할 수 없다는 전제가 쓰인다. *Err*는 두 실패의 원인을 바꾸지 않고 돌려준다.

성공하는 실행의 *Ok*는 한 줄을 실행할 때마다 나머지 문제를 남긴다. $`ρ_A`에서 다섯 명령을 $`[D]` 위에서 실행하는 경우를 보자. 표의 각 행은 한 번의 `run` 호출이다. 오른쪽의 목록과 스택이 다음 행에서 다시 함께 나타난다. 왼쪽에서 이미 실행한 명령은 다음 행에 적지 않는다.

:::table +header
*
  * 아직 실행할 명령
  * 현재 스택
  * 적용하는 규칙과 다음 스택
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
  * $`\textsf{Nil}`, $`\mathrm{ok}([S,D])` 반환
:::

마지막 행의 $`\mathrm{ok}([S,D])`는 빈 명령열에 대한 답이다. 한 행 위의 *Ok*는 그 답을 복사해 전치 한 개가 남았던 실행의 답으로 삼는다. 같은 방식으로 첫 행까지 올라가면 처음 다섯 줄의 답도 $`\mathrm{ok}([S,D])`다. 결과를 표의 아래에서부터 판정한다고 해서 명령도 역순으로 읽는 것은 아니다. 각 행의 전제에 들어갈 스택은 위에서 아래로, 성공한 결과가 가리키는 등식은 아래에서 위로 읽는다. 처음부터 끝까지의 실행을 종이 규칙으로 정당화한다는 것은 두 방향을 모두 따라갈 수 있다는 뜻이다.

정의 6.2에는 앞으로 몇 번 실행할지 가늠하기 어려운 경우가 없다. 성공해서 재귀 호출을 할 때마다 남은 명령 목록이 한 칸 짧아지고, 실패하거나 목록이 비면 호출을 끝낸다. 또 각 스택과 명령에서 정의 6.1이 결과 하나를 정한다. 그래서 명령열을 실행하는 관계를 따로 만들지 않고, `run`을 유한 목록에 대한 재귀 함수로 정의할 수 있다. 4장의 재작성 관계에서는 어느 부분식의 전치를 먼저 지울지 선택했지만, 여기서 첫 명령은 목록의 머리 하나로 정해져 있다.

Lean의 `do`에서 `let next ← step ρ instr stack`은 *Ok*의 $`t`를 `next`에 붙여 나머지 실행으로 넘긴다. *Err*인 경우에는 `next`를 바인딩하지 않고 그 오류가 반환된다. 이 두 줄은 `step ρ instr stack >>= run ρ code`로도 쓸 수 있다. `run ρ code`에 시작 스택 인수 하나가 남아 있어서, 성공한 스택을 전달할 함수 자리에 들어간다.

```lean (name := run)
def run (ρ : Env) : List Instr → Stack → Except VMError Stack
  | [], stack => .ok stack
  | instr :: code, stack => do
    let next ← step ρ instr stack
    run ρ code next
```

접은 식과 원래 식의 명령열을 Lean 목록으로 쓴다. 비교용 명령열 `shortCode`에서는 덧셈에 쓰일 $`B`를 올리는 명령을 뺐다. `++`는 왼쪽 목록의 끝에 오른쪽 목록을 붙인다. 원래 식의 코드는 접은 코드의 첫 세 줄을 공유한 뒤 전치 둘을 더 실행한다.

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

`foldedCode`의 성공과 모양 오류는 시작 스택 아래에 무엇이 있든 같은 방식으로 계산된다. 성공의 값 `S`는 2×3이고, 원소는 $`A[i,j]+B[i,j]`로 정한 행렬이다. 스택 부족 예에서는 시작 스택을 `[]`로 명시했다. 예를 들어 시작 스택이 $`[B]`이면 `shortCode`는 $`[A,B]`를 만들고, 두 행렬이 2×3이라서 $`[S]`로 성공한다. 같은 명령열이라도 시작 스택에 따라 결과가 갈리는 사례다.

```lean (name := folded_runs)
example (rest : Stack) : run ρA foldedCode rest = .ok (S :: rest) := rfl

example (rest : Stack) :
    run ρD foldedCode rest = .error (.eval (.shapeMismatch (3, 1) (2, 3))) := rfl

example : run ρA shortCode [] = .error (.stackUnderflow 2) := rfl
```

세 등식의 양변이 `rfl`로 확인되는 까닭을 첫 번째 등식에서 보자. `run`을 한 번 펼치면 `step`의 이름 조회가 $`A`를 꺼낸다. 그 다음 펼침으로 $`B`가 올라가고, 덧셈은 두 축 길이가 같다는 검사를 통과한다. 빈 명령열까지 펼치면 오른쪽의 `.ok (S :: rest)`와 같은 항이 된다. 둘째 등식에서는 덧셈의 모양 검사가, 셋째에서는 스택 패턴 검사가 계산을 일찍 끝낸다. 손으로 적용한 규칙을 Lean이 정의를 펼쳐 따라가는 셈이다. 첫 두 등식은 접은 코드를 임의의 시작 스택 `rest`에서 실행한다. 셋째 등식은 빈 스택에서 짧은 코드를 실행한다. 이어지는 정리에서는 시작 스택과 명령열을 모두 임의로 둔다.

:::disclosure
Lean으로 확인하기 · 실행 결과를 출력하는 방법

`Matrix`는 원소를 함수로 담으므로 Lean은 행렬을 그대로 출력하거나 `==`로 비교하지 못한다. 2장의 `observe`가 식의 값을 1장의 `view`로 바꾸었듯이, `observeStack`은 성공한 스택의 행렬마다 `view`를 적용해 모양과 행 목록의 쌍으로 바꾼다. 오류는 그대로 둔다. 7장도 실행 결과를 이 `Observation`으로 읽는다.

```lean
inductive Observation where
  | ok (stack : List ((Nat × Nat) × List (List Int)))
  | error (reason : VMError)
  deriving Repr, DecidableEq

def observeStack : Except VMError Stack → Observation
  | .ok stack => .ok (stack.map view)
  | .error err => .error err
```

4.2절에서 피연산자 순서를 뒤집은 코드를 두 환경에서 실행해 보자. 성공한 스택은 꼭대기 행렬부터 적힌다. $`ρ_A`에서는 합 $`S`의 모양과 두 행이 나오고, $`ρ_D`에서는 모양이 $`(2×3,\,3×1)`의 순서로 담긴 오류가 나온다.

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

같은 방식으로 4.2절의 두 모양 오류와, 시작 스택 $`[D]`에서 접은 코드 뒤에 전치를 붙인 실행을 확인한다.

```lean
#guard observeStack (run ρA [.add] [D, B, A]) ==
  .error (.eval (.shapeMismatch (2, 3) (3, 1)))
#guard observeStack (run ρA [.add] [transpose S, D]) ==
  .error (.eval (.shapeMismatch (3, 1) (3, 2)))
#guard observeStack (run ρA foldedCode [D]) == .ok [view S, view D]
#guard observeStack (run ρA (foldedCode ++ [.transpose]) [D]) ==
  .ok [view (transpose S), view D]
```
:::

# 이어 붙인 실행
%%%
tag := "run-append"
%%%

접은 코드 뒤에 전치 하나를 붙여 $`ρ_A`와 $`[D]`에서 실행한다고 하자. 앞의 세 줄을 실행하면 $`[S,D]`가 나온다는 것을 이미 알았다. 그러면 처음부터 네 줄을 다시 펼칠 필요 없이 $`[S,D]`에서 `transpose`만 실행해 $`[τ(S),D]`를 구할 수 있어야 한다. $`ρ_D`라면 접은 코드의 결과가 모양 오류다. 합 뒤에 `transpose`를 붙인 명령열도 같은 오류를 내야 한다. 순차 실행 정리는 앞부분이 성공할 때와 실패할 때의 두 계산을 명령열의 길이에 관계없이 보장한다.

명령열 뒤에 다른 명령열을 붙이는 표기는 $`p++q`다. 예를 들어 $`p=[\mathrm{load}\ x,\mathrm{push}\ B]`이고 $`q=[\mathrm{add}]`이면 $`p++q`는 접은 코드다. `++`의 종이 위 계산은 왼쪽 목록의 두 식으로 충분하다. $`[]++q=q`이고, $`(i::p)++q=i::(p++q)`다. 처음 보는 명령은 오른쪽에 무엇을 붙였는지에 따라 달라지지 않는다. 왼쪽 목록이 비기 전까지 첫 명령은 계속 왼쪽 목록에서 나온다.

오류를 반환할 수 있는 계산에 함수를 이어 붙이는 표기는 `>>=`다. 결과가 $`\mathrm{ok}(t)`이면 $`\mathrm{ok}(t) >>= f`의 뜻은 $`f(t)`다. 결과가 $`\mathrm{error}(d)`이면 $`\mathrm{error}(d) >>= f`는 같은 $`\mathrm{error}(d)`다. 예컨대 앞부분의 스택 $`[S,D]`를 넘길 때는 $`f`가 “후속 명령열을 전달받은 스택에서 실행한다”는 함수이고, 앞부분이 $`ρ_D`에서 실패하면 $`f`를 적용할 스택이 없다. Lean은 이 두 식을 `Except`에 대한 `>>=`로 제공한다.

*정리 6.3 (순차 실행).* 모든 환경 $`ρ`, 명령열 $`p,q`, 시작 스택 $`s`에 대해 다음 등식이 성립한다.

$$`\mathrm{run}\ ρ\ (p++q)\ s = (\mathrm{run}\ ρ\ p\ s >>= \mathrm{run}\ ρ\ q)`

왼쪽은 명령을 먼저 이어 붙여 한 번 실행한다. 오른쪽은 앞부분 $`p`부터 실행하고, 성공했을 때만 얻은 스택을 넘겨 $`q`를 실행한다. 두 계산이 같은 이유를 보이려면 $`p`의 첫 명령을 양쪽에서 같은 스택에 실행한 뒤, 남은 명령을 마저 비교하면 된다. $`ρ`와 $`q`를 하나씩 고정하고 $`p`에 대해 귀납하되, 귀납가정은 모든 시작 스택에서 쓸 수 있게 둔다.

*빈 명령열.* $`p=[]`이면 왼쪽은 $`\mathrm{run}\ ρ\ q\ s`다. 오른쪽의 앞부분 $`\mathrm{run}\ ρ\ []\ s`는 정의 6.2의 *Nil*에 의해 $`\mathrm{ok}(s)`다. 성공을 받은 `>>=`는 $`s`를 $`q`에 넘긴다. 따라서 오른쪽도 $`\mathrm{run}\ ρ\ q\ s`다. 이 경우에는 $`q`에서 무슨 일이 생기는지 알 필요가 없다. 양쪽 모두 똑같은 $`q`의 실행을 요구한다.

*비어 있지 않은 명령열.* 앞부분을 $`i::p'`라 하자. 왼쪽의 명령열은 $`i::(p'++q)`이고, 오른쪽에서 먼저 실행하는 명령열은 $`i::p'`다. 어느 쪽이든 $`ρ`에서 $`i`를 같은 스택 $`s`에 실행한다. $`\mathrm{step}\ ρ\ i\ s`의 결과가 오류일 때와 성공일 때를 각각 보자.

*첫 명령이 실패한다.* $`\mathrm{step}\ ρ\ i\ s=\mathrm{error}(d)`라고 하자. 왼쪽은 *Err*에 의해 $`\mathrm{error}(d)`다. 오른쪽은 *Err*에 의해 앞부분의 실행이 $`\mathrm{error}(d)`다. 그 오류를 받은 `>>=`도 같은 $`\mathrm{error}(d)`다. 첫 명령 다음에는 양쪽 모두 실행할 일이 없어 귀납가정을 쓰지 않는다.

*첫 명령이 성공한다.* $`\mathrm{step}\ ρ\ i\ s=\mathrm{ok}(t)`라고 하자. 왼쪽은 *Ok*에 의해 $`t`에서 $`p'++q`를 실행한다. 오른쪽은 먼저 $`t`에서 $`p'`를 실행하고, 그 결과를 `>>=`로 $`q`에 연결한다. 두 식이 바로 $`p'`의 귀납가정에 $`t`를 넣은 등식이다.

$$`\mathrm{run}\ ρ\ (p'++q)\ t = (\mathrm{run}\ ρ\ p'\ t >>= \mathrm{run}\ ρ\ q)`

여기서 시작 스택이 왜 바뀌었는지가 증명의 핵심이다. $`i`가 `load x`라면 $`t=ρ(x)::s`이므로 길이부터 달라진다. $`i`가 `transpose`라면 길이는 같아도 꼭대기가 $`τ(m)`으로 바뀔 수 있다. 처음 정한 $`s` 하나에 대해서만 등식이 참이라고 가정했다면, $`t`에서 비교할 두 실행에 그 가정을 쓸 이유가 없다. 귀납가정이 모든 스택에 대해 주어졌으므로 $`t`가 어떤 스택이든 위 등식을 얻는다.

실행을 둘로 자르는 위치를 바꿔도 이 등식을 쓸 수 있다. $`ρ_D`에서 접은 코드의 첫 두 명령을 $`p`, 마지막 덧셈을 $`q`라 두면 $`p`는 $`[B,D]`로 성공한다. 그래서 정리의 오른쪽은 $`q`를 그 스택에서 실행하며, 모양 오류는 $`q`에서 생긴다. 같은 오류를 포함하는 세 명령 전부를 새 $`p`라 두고 $`q`를 `[transpose]`로 잡으면 새 $`p`가 실패하고, 새 $`q`를 시작하지 않는다. 두 번 모두 코드의 첫 세 줄과 환경은 같다. “앞부분이 성공했다”라는 판단에는 명령이 어디까지 들어 있는지 함께 적어야 하는 이유다.

세 명령열을 여러 번 이어 붙일 때도 앞부분과 다음 부분의 경계를 차례로 고르면 된다. 접은 코드 다음에 전치를 한 번씩 따로 붙이고 $`ρ_A`와 $`[D]`를 넣으면, 정리 6.3을 두 번 써서 $`[S,D]`, $`[τ(S),D]`, $`[S,D]`를 차례로 얻는다. 같은 위치에서 $`ρ_D`를 넣으면 첫 번째 조각의 모양 오류가 나머지 두 조각을 모두 건너뛴다. 조각의 경계를 골라 증명하면 이미 알고 있는 실행 결과를 다시 계산할 필요가 없다. 긴 명령열에서 실제로 넘겨 주는 것은 명령열 자체가 아니라 바로 앞 조각이 성공하고 남긴 스택이다.

*따름 (오류 뒤의 명령은 실행되지 않는다).* $`p`를 $`s`에서 실행해 $`\mathrm{error}(d)`를 얻었다면, 어떤 $`q`를 붙여도 같은 $`\mathrm{error}(d)`를 얻는다. 정리 6.3의 오른쪽에 앞부분의 등식을 대입하면 $`\mathrm{error}(d) >>= \mathrm{run}\ ρ\ q`가 되고, 오류에서의 `>>=`가 그 오류를 돌려준다. 정의 6.2가 첫 줄에서 실패할 때 나머지를 생략했다면, 이 따름은 앞부분 안의 어느 줄에서 실패했든 뒤에 붙인 부분 전체를 시작하지 않음을 말한다.

# Lean에서 시작 스택을 일반화하기
%%%
tag := "generalize-stack"
%%%

정리 6.3의 귀납가정을 Lean에 어떻게 요청할까? 정리의 스택 인수 `stack`은 처음에는 문맥에 하나의 값으로 들어 있다. `induction first`만 하면 그 값을 고정한 채로 `first`를 나눈다. `induction first generalizing stack`은 시작 스택을 목표 쪽으로 돌려보내, 짧은 명령열에 대한 귀납가정에도 스택을 인수로 받게 한다. 정리 안에서 그대로 둘 것은 환경 `ρ`와 후속 명령열 `second`다. 명령 하나를 실행해도 두 값은 그대로이고, 귀납 단계는 같은 후속 명령열을 비교한다. [_The Hitchhiker’s Guide to Logical Verification_](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf)(2026년판) 6.7절에도 고정된 변수를 귀납가정에서 새 값으로 바꾸지 못하는 예가 있다.

Lean 증명은 빈 명령열과 첫 명령이 있는 명령열을 나눈다. 후자의 경우에는 첫 명령을 정확히 한 번 펼칠 수 있도록 `List.cons_append`로 이어 붙인 목록의 첫 명령을 드러낸다. 그다음 `run`을 펼쳐 양쪽의 첫 걸음을 보이게 하고, 바로 그 걸음의 결과를 두 경우로 나눈다.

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

:::disclosure
Lean 4 형식화 · `Chapter06.run_append`

동반 모듈 `ToyJaxBook.Core.Ch06`는 이어 붙인 명령열의 순차 실행을 `run_append`로 증명한다. [전체 증명 보기](lean/Ch06.html#run_append).
:::

산문의 경우와 Lean의 줄을 맞춰 읽으면 `ih`가 필요한 자리가 한 곳임을 볼 수 있다. `simp only`의 역할은 덧셈의 모양을 계산하는 데 있지 않다. 아직 어떤 명령인지 모르는 `instr`를 그대로 둔 채 `step ρ instr stack`이 두 식에서 같다는 사실을 드러낸다. 그래서 `cases step ρ instr stack` 다음에 명령 종류별로 네 가지를 다시 증명할 필요가 없다.

:::table +header
*
  * 종이에서 한 일
  * Lean에서 대응하는 줄
*
  * 왼쪽 명령열에 귀납하고 모든 시작 스택을 허용한다.
  * `induction first generalizing stack`
*
  * $`[]++q=q`이고 빈 실행은 $`s`를 넘긴다.
  * `| nil => rfl`
*
  * 두 실행에서 같은 첫 명령을 드러낸다.
  * `simp only [List.cons_append, run]`
*
  * 두 식에 발생한 같은 오류를 비교한다.
  * `| error reason => rfl`
*
  * 새 스택 $`t`에서 남은 명령열의 귀납가정을 쓴다.
  * `| ok next => exact ih next`
:::

`generalizing stack`을 빼면 첫 명령이 실패하는 경우는 여전히 `rfl`이다. 문제는 첫 명령이 성공했을 때 나온다. `ih`가 말하는 등식의 시작 스택은 `stack`이고, 목표에 들어 있는 스택은 `next`다. 아래 예에서는 `fail_if_success`로 그 자리에서 `exact ih`가 실패함을 확인한다. 정리 6.3을 처음 증명하는 중이라면 아직 `run_append`가 없으므로 여기서 막힌다. 그때는 귀납 단계로 돌아가 `generalizing stack`을 지정해야 한다. 아래 예의 마지막 줄은 이미 증명한 `run_append`로 남은 목표를 닫아, 실패하는 자리까지 포함해 예제 파일을 검사할 수 있게 한다.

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

실제 계산에서는 `run`을 긴 목록 전체에 대해 펼치기 전에, 아는 한 덩어리를 등식으로 떼어 낼 수 있다. 앞부분이 실패한다는 등식이 이미 있으면 정리 6.3으로 한 번 나누고 `h`로 앞부분의 결과를 바꾸면 된다. 7장에서 직접 쓸 정리는 `Chapter06.run_append`이고, 이 오류의 따름은 `Chapter06.run_append_error`다. 둘은 기계 정의와 같은 `Chapter06.Core` 모듈에 있다.

```lean (name := run_append_error)
theorem run_append_error (ρ : Env) (first second : List Instr)
    (stack : Stack) (err : VMError) (h : run ρ first stack = .error err) :
    run ρ (first ++ second) stack = .error err := by
  rw [run_append, h]
  rfl
```

이제 전치 두 개를 원래 코드에 돌려놓자. 성공 환경에서는 접은 코드가 $`S::s`를 남긴다는 등식으로 앞부분을 치환하고, 뒤의 두 명령이 먹는 스택을 구한다. `change`가 보여 주는 새 목표는 꼭대기 $`τ(τ(S))`를 $`S`로 돌리는 등식이다. 1장 정리 1.5의 행렬 법칙 `transpose_twice`가 그 자리에 쓰인다. 실패 환경에서는 접은 코드가 모양 오류를 낸다는 등식을 방금 본 따름에 준다. 뒤의 두 전치는 시작하지 않는다.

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

성공 증명은 뒷부분의 전치 규칙을 실제로 계산한다. 오류 증명은 뒷부분이 어떻게 생겼든 같은 오류를 반환하는 따름을 사용한다. 두 계산을 한데 놓으면 $`E`와 접은 식을 손으로 옮긴 이 두 명령열에 대해, 성공에서는 스택 위의 값이 같고 실패에서는 오류가 같다는 것을 알 수 있다. 임의의 식을 명령열로 옮기는 방법은 아직 주어지지 않았다.

# 손 번역의 한계
%%%
tag := "translation-by-hand"
%%%

$`E`에서는 `load x`와 `push B`를 고르면 두 피연산자가 준비됐다. 오른쪽에 식 하나가 더 들어간다면, 오른쪽 값이 나올 때까지도 왼쪽 값을 보관해야 한다. 예컨대 $`x+T(T(⟨B⟩))`를 손으로 옮기면 $`A`를 먼저 올리고 $`B`를 올린 다음, 두 전치가 각각 꼭대기만 바꾸어 $`[B,A]`를 복원한다. 마지막 덧셈은 여전히 $`A+B`를 구한다. 7장에서 오른쪽 식의 번역에 대해 증명해야 하는 출발점은 빈 스택이 아니다. 이미 $`A`가 올라간 스택에서 오른쪽 코드가 그 위에 값을 하나 더 남겨야 한다. 오른쪽 식의 깊이나 시작 스택의 길이를 고정하면 그 자리에서 쓸 수 있는 정리를 얻기 어렵다.

또 하나 달라지는 것은 같은 명령열을 붙이는 위치다. 세 명령짜리 접은 코드 뒤에 `[add]`를 붙여 보자. 어느 줄이 실패하는지 알려면 두 번 나오는 `add`를 구분해야 한다. 정리 6.3을 쓰면 앞의 세 줄의 결과를 먼저 이름 붙이고, 그 결과가 성공일 때만 뒤의 한 줄을 따로 실행할 수 있다.

:::table +header
*
  * 환경과 시작 스택
  * 앞 세 줄의 결과
  * 이어 붙인 `add` 이후
*
  * $`ρ_A`, $`[]`
  * $`\mathrm{ok}([S])`
  * $`\mathrm{error}(\mathrm{stackUnderflow}(2))`
*
  * $`ρ_D`, $`[]`
  * $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`
  * 앞 세 줄의 오류를 그대로 반환
*
  * $`ρ_A`, $`[D]`
  * $`\mathrm{ok}([S,D])`
  * $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`
*
  * $`ρ_A`, $`[B]`
  * $`\mathrm{ok}([S,B])`
  * $`\mathrm{ok}([B+S])`
:::

첫째 줄은 접은 식의 계산이 성공했지만, 후속 명령이 $`[S]`에서 요구하는 두 값 중 하나만 얻는 경우다. 둘째 줄은 앞의 덧셈에서 실패해 후속 명령에 넘길 스택이 생기지 않는다. 셋째 줄의 오류 값은 둘째 줄과 같지만 생긴 위치가 다르다. $`ρ_A`이므로 앞의 덧셈은 성공하며, 후속 명령에서 왼쪽 $`D`와 오른쪽 $`S`를 더하려다 실패한다. 결과에 오류를 낸 명령의 위치는 들어 있지 않으므로, 두 오류를 어느 명령이 냈는지 알려면 앞부분의 실행까지 들여다봐야 한다. 넷째 줄은 후속 명령이 시작할 때 아래쪽 $`B`도 실제 피연산자가 되는 경우다. 그 합의 행은 $`[0, 1, 2], [3, 4, 5]`다.

이 표를 통해 “시작 스택은 보존된다”라는 말을 어디에 붙여야 하는지도 알 수 있다. 접은 코드의 첫 세 줄이 성공하면 $`s` 위에 $`S` 하나를 더 남긴다. 뒤에 어떤 코드를 붙이든 항상 $`s`가 남는다고 하면 넷째 줄이 반례다. $`s=[B]`가 두 번째 덧셈의 왼쪽 피연산자로 소비됐다. 순차 실행 정리가 약속하는 것은 뒤의 코드가 앞부분이 남긴 스택에서 시작한다는 사실이다. 이후 그 스택에서 무엇을 꺼내는지는 뒤의 코드가 정한다.

빈 명령열과 빈 스택도 서로 다른 입력이다. 예를 들어 $`[D,A]`에서 빈 명령열을 실행하면 $`\mathrm{ok}([D,A])`이고, 빈 스택에서 `[transpose]`를 실행하면 $`\mathrm{error}(\mathrm{stackUnderflow}(1))`이다. 빈 스택의 `[add, push B]`는 둘째 줄에서 스택을 보충할 기회가 생기지 않는다. 첫 명령이 필요한 두 칸이 아직 없어서 즉시 `stackUnderflow 2`를 낸다. 뒤에 올 명령까지 살펴 어느 순간에 필요한 값이 생기는지 세어 보는 방법으로는 이 실행을 설명할 수 없다. 각 명령의 조건을 검사할 자리는 그 명령 바로 앞이다.

:::disclosure
Lean으로 확인하기 · 표와 빈 입력

`observeStack`으로 위 표의 네 줄, $`x+T(T(⟨B⟩))`의 손 번역, 빈 명령열과 빈 스택의 예, 4.3절에서 시작 스택 $`[B]`로 성공한 `shortCode`를 확인한다. 표 넷째 줄의 합은 모양과 행으로 적었다.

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
#guard observeStack (run ρA [] [D, A]) == .ok [view D, view A]
#guard observeStack (run ρA [.transpose] []) == .error (.stackUnderflow 1)
#guard observeStack (run ρA [.add] []) == .error (.stackUnderflow 2)
#guard observeStack (run ρA [.add, .push B] []) == .error (.stackUnderflow 2)
#guard observeStack (run ρA shortCode [B]) == .ok [view S]
```
:::

이 기계는 다음 줄로 가는 명령만 가진다. 분기, 되돌아가기, 함수 호출, 이름 변경을 넣으면 실행 중에 무엇을 상태로 간직할지와 멈추는 조건을 다시 정해야 한다. 이 책의 범위에서는 고정된 환경과 유한 명령열이면 충분하다. 다음 장에서는 손으로 정한 세 줄과 다섯 줄을 한 식의 번역 사례로 되찾는다. 새로 증명할 것은 모든 식에서 생성 코드가 원래 시작 스택 위에 값 하나를 남기거나 소스의 첫 오류로 끝난다는 사실이다. 그 사실과 정리 6.3을 함께 쓰면, 생성 코드 뒤에 전치나 덧셈을 붙였을 때 무엇이 이어지고 어디에서 멈추는지 각각 설명할 수 있다.

# 이 장에서 새로 소개한 Lean 구성 요소
%%%
tag := "constructs-machine"
%%%

:::table +header
*
  * 종류
  * 구성 요소
  * 쓰임
*
  * 타입과 표기
  * `List`, `[]`, `::`, `++`
  * 유한 목록, 빈 목록, 머리 추가, 이어 붙이기.
*
  * 패턴
  * 겹치는 패턴
  * 먼저 맞는 가지를 고른다. `.add, _`는 두 칸을 읽는 패턴 뒤에 둔다.
*
  * 계산
  * `>>=`
  * 성공한 결과를 다음 함수에 넘기고, 오류는 그대로 돌려준다.
*
  * 함수
  * `Except.mapError`
  * 실패의 원인만 바꾼다.
*
  * 전술
  * `induction … generalizing`
  * 지정한 변수를 귀납가정에서 새 값으로 선택할 수 있게 한다.
*
  * 정리
  * `List.cons_append`
  * 왼쪽 목록에 머리가 있을 때 그 머리를 이어 붙인 목록의 머리로 드러낸다.
:::

명령 직전의 스택과 오류를 먼저 예측하는 문제는 [연습](chapter-06/index.html#ch06-exercises)에 있다. 꼭대기 행렬에 정수 배율을 곱하는 명령을 더하면 정리 6.3의 어느 줄을 다시 써야 하는지는 [과제](chapter-06/index.html#ch06-homework)에서 확인한다.

# 연습
%%%
tag := "ch06-exercises"
number := false
%%%

물음마다 명령 직전의 스택을 종이에 적은 다음 시작 파일의 `sorry`를 채운다. 스택은 맨 위부터 쓴다. 실습 파일을 받는 방법과 검사기 사용법은 [1장의 연습](chapter-01/index.html#ch01-exercises) 첫머리에 있다. 아래 명령은 `pilot/`에서 실행한다.

## C06-OPERANDS · `add` 직전에 무엇이 있는가
%%%
tag := "C06-OPERANDS"
%%%

세 실행에서 `add` 직전의 스택을 종이에 적는다.

* (1a) 빈 스택에서 `[load x, add]`를 실행한다. `x = A`이면 값 하나가 오른다.
* (1b) `x = D`에서 접은 코드의 `add` 직전 스택에는 어떤 두 값이 있는가?
* (1c) `x = A`에 같은 접은 코드를 실행한다. `add` 직전의 두 값과 실행 뒤의 꼭대기를 적는다.

각 오류가 요구한 개수 또는 검사한 두 모양을 순서까지 써 보라. Lean에서는 세 실행의 결과를 적은 정리 `operands_short`, `operands_mismatch`, `operands_sum`을 증명한다.

```
cp -n exercises/06/C06-OPERANDS.lean MyC06Operands.lean
python3 check_exercise.py C06-OPERANDS MyC06Operands.lean
```

[풀이](chapter-06/index.html#sol-C06-OPERANDS)

:::disclosure
힌트 · 덧셈 규칙의 패턴

스택 $`[A]`는 $`b::a::s` 꼴과 맞는가? 맞지 않으면 정의 6.1의 어느 행이 쓰이는가? 두 값이 있을 때는 아래에 있는 값이 `addMatrices`의 첫 번째 인수다.
:::

:::disclosure
힌트 · Lean 증명

세 등식 모두 환경과 시작 스택이 정해져 있다. `rfl`은 `run`과 `step`을 끝까지 펼쳐 양변을 비교한다.
:::

## C06-PREPARE · 준비 코드와 뒤이어 실행할 명령
%%%
tag := "C06-PREPARE"
%%%

`prepare`는 접은 코드의 앞 두 명령이다. 시작 스택 `[D]`에서 준비가 끝나면 무엇이 남는가? `combine`을 붙여 그 스택에서 합을 구한 뒤 전치한다. 처음부터 있었던 `D`의 위치도 확인하라.

Lean에서는 `prepare_on_D`를 먼저 증명한다. `prepare_then_combine`에서는 준비 후의 스택을 다시 계산하는 대신 정리 6.3으로 앞뒤를 나눈 다음, 바로 앞의 결과를 쓰라.

```
cp -n exercises/06/C06-PREPARE.lean MyC06Prepare.lean
python3 check_exercise.py C06-PREPARE MyC06Prepare.lean
```

[풀이](chapter-06/index.html#sol-C06-PREPARE)

:::disclosure
힌트 · 앞뒤 나누기

`rw [run_append]`는 목표의 `run ρA (prepare ++ combine) [D]`를 `run ρA prepare [D] >>= run ρA combine`으로 바꾼다. 그다음 어느 등식으로 앞부분을 바꿀 수 있는가?
:::

## C06-FAILURE · 같은 후속 코드, 두 실패 위치
%%%
tag := "C06-FAILURE"
%%%

빈 스택에서 접은 코드 뒤에 `[add]`를 붙인다. 두 환경 중 어느 쪽에서 첫 번째 `add`가 실패하는가? 나머지 환경에서 첫 번째 `add`까지 성공하는 스택을 적고, 다음 `add`가 낼 오류를 예상하라.

Lean에서는 두 등식 `failure_on_A`, `failure_on_D`를 정리 6.3 또는 그 따름을 써서 증명한다.

```
cp -n exercises/06/C06-FAILURE.lean MyC06Failure.lean
python3 check_exercise.py C06-FAILURE MyC06Failure.lean
```

[풀이](chapter-06/index.html#sol-C06-FAILURE)

:::disclosure
힌트 · 어느 정리를 쓸까

앞부분이 성공하는 환경에서는 `run_append`로 나눈 뒤 앞부분의 결과를 `have`로 적어 바꾼다. 앞부분이 실패하는 환경에서는 `run_append_error`에 앞부분의 오류 등식을 `rfl`로 준다.
:::

# 과제
%%%
tag := "ch06-homework"
number := false
%%%

정수 `a`가 든 명령 `scale a`를 기계 명령에 추가한다. 스칼라곱은 1장 과제와 같이 행과 열의 수를 그대로 두고 각 좌표의 값에 `a`를 곱한다. 여기서는 기계만 확장한다. 앞 장의 확장 식이나 평가 규칙은 사용하지 않는다.

세 과제가 함께 쓰는 확장 기계는 아래와 같다. `ScaleInstr`의 `base i`는 본문의 명령 `i`를 감싸고, `stepScale`은 그 명령을 본문의 `step`으로 실행한다. `scale a`는 꼭대기 행렬 하나에 `a`를 곱한다. `runScale`은 정의 6.2에서 한 걸음 함수만 `stepScale`로 바꾼 것이다. 7장의 과제도 이 정의를 그대로 쓴다.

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

## C06-SCALE · 한 값에서 스칼라곱 계산하기
%%%
tag := "C06-SCALE"
%%%

먼저 빈 스택과 `m :: rest`에서 `scale a`의 종이 규칙을 각각 쓴다. 각 규칙의 결과가 무엇인지 적는다. 확장 타입의 `base i`는 본문의 `step`으로 기존 명령을 실행한다. 두 규칙에 배율 0을 대입하면 각각 어떤 일이 일어나는가? 왜 빈 스택에서는 영행렬을 만들 수 없으며, 스택에 값이 있을 때 영행렬의 크기는 무엇으로 정하는가?

Lean에서는 `stepScale`로 종이 규칙을 확인한다. `scale_empty`와 `scale_top`은 두 규칙이고, `scale_zero_empty`와 `scale_zero_top`은 배율 0을 넣은 경우다.

```
cp -n exercises/06/C06-SCALE.lean MyC06Scale.lean
python3 check_exercise.py C06-SCALE MyC06Scale.lean
```

[풀이](chapter-06/index.html#sol-C06-SCALE)

:::disclosure
힌트 · 영행렬의 모양

`scaleMatrix 0 m`은 어느 행렬의 행과 열의 수를 그대로 쓰는가? 빈 스택에서는 그 행렬을 어디에서 얻을 수 있는가?
:::

## C06-APPEND · 정리 6.3 다시 증명하기
%%%
tag := "C06-APPEND"
%%%

`runScale`은 정의 6.2에서 한 걸음 함수만 `stepScale`로 바꾼 것이다. 정리 6.3과 같은 식을 증명하라. 귀납 단계에서 `stepScale`을 펼쳐 명령을 하나씩 다루지 않고, 어느 식의 두 결과를 다루면 되는지 밝힌다. 그 두 경우가 새 명령의 빈 스택과 비어 있지 않은 스택을 각각 어떻게 처리하는지 한 문장씩 적어라.

Lean에서는 `runScale_append`를 증명한다.

```
cp -n exercises/06/C06-APPEND.lean MyC06Append.lean
python3 check_exercise.py C06-APPEND MyC06Append.lean
```

[풀이](chapter-06/index.html#sol-C06-APPEND)

:::disclosure
힌트 · 본문의 증명과 비교하기

4.5절의 `run_append` 증명에서 `run`과 `step`을 각각 무엇으로 바꾸면 되는가? 귀납가정이 모든 시작 스택에서 쓰이도록 무엇을 일반화해야 하는가?
:::

## C06-POSITION · 준비하는 명령의 위치
%%%
tag := "C06-POSITION"
%%%

시작 스택이 `[]`일 때 `[load x, scale 0]`은 무엇을 남기는가? 두 명령을 바꾸면 어떻게 되는가? 순서를 바꾼 쪽은 첫 걸음의 결과와 정리의 오류 가지를 연결해 설명하라.

Lean에서는 두 실행 결과 `position_load_first`, `position_scale_first`를 증명한다.

```
cp -n exercises/06/C06-POSITION.lean MyC06Position.lean
python3 check_exercise.py C06-POSITION MyC06Position.lean
```

[풀이](chapter-06/index.html#sol-C06-POSITION)

:::disclosure
힌트 · 첫 걸음

순서를 바꾼 쪽에서 첫 명령 `scale 0`은 어떤 스택을 받는가? 그 걸음이 오류라면 `runScale`의 정의에서 나머지 명령은 어떻게 되는가?
:::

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

`add` 직전의 스택은 각각 $`[A]`, $`[B,D]`, $`[B,A]`다. (1a)에서는 $`[A]`가 두 칸 패턴과 맞지 않아 `stackUnderflow 2`가 난다. 2는 `add`가 요구하는 두 칸이다. (1b)에서 왼쪽 값은 $`D`이고 오른쪽 값은 $`B`이므로 오류는 $`\mathrm{mismatch}(3×1,\,2×3)`이다. (1c)에서는 두 값이 모두 2×3이어서 실행 뒤 꼭대기는 $`S`다. 세 등식은 모두 정의를 펼친 계산이므로 `rfl`로 닫힌다.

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

준비가 끝나면 $`[B,A,D]`다. 결합 명령 두 개는 $`[S,D]`를 거쳐 $`[τ(S),D]`에 이른다. 처음부터 있던 $`D`는 줄곧 맨 아래에 남는다. 둘째 증명은 `run_append`로 `prepare`와 `combine`의 경계에서 나누고, `prepare_on_D`로 앞부분을 바꾼 뒤 남은 두 명령만 계산한다.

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

$`ρ_A`에서는 첫 합 뒤 $`[S]`가 되어 두 번째 `add`가 스택 부족을 낸다. $`ρ_D`에서는 첫 `add`의 모양 오류가 최종 결과다. 두 번째 `add`를 시작할 스택은 생기지 않는다. 첫 증명은 앞부분의 성공 등식 `h`로 바꾼 뒤 남은 `add` 하나를 계산하고, 둘째 증명은 따름 `run_append_error`에 앞부분의 오류 등식을 준다.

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

`m :: rest`에서는 `ok (scaleMatrix a m :: rest)`다. `[]`에서는 `error (stackUnderflow 1)`이다. 배율 0을 넣어도 두 규칙은 그대로 적용된다. 0을 곱할 때도 한 행렬을 읽어 그 모양의 영행렬을 만든다. 빈 스택에는 그 모양을 줄 값이 없다. 스택에 값이 있으면 영행렬의 크기는 꼭대기 행렬의 모양이 정한다.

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

첫 명령이 `scale a`이고 스택이 비었으면 `stepScale`이 `error`를 내므로 오류 가지로 간다. 스택이 `m :: rest`면 성공 가지로 가며, 귀납가정에 `scaleMatrix a m :: rest`를 넣는다. 증명은 `stepScale`의 두 결과만 보므로 본문의 정리와 같은 줄로 적을 수 있다.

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

먼저 `load x`를 실행하면 `A`가 올라가고 `scale 0`은 2×3 영행렬 하나를 남긴다. 순서를 바꾸면 첫 명령에서 스택 부족이 나므로 `load x`로 건너갈 수 없다. `[scale 0, load x]`를 `[scale 0] ++ [load x]`로 나누어 보면 앞부분이 오류이므로 정리의 오류 가지가 그 오류를 그대로 돌려준다. 두 등식은 모두 계산으로 닫힌다.

```lean -keep
theorem position_load_first :
    runScale ρA [.base (.load "x"), .scale 0] [] = .ok [scaleMatrix 0 A] := rfl

theorem position_scale_first :
    runScale ρA [.scale 0, .base (.load "x")] [] = .error (.stackUnderflow 1) := rfl
```

```lean -show
end Chapter06
```
