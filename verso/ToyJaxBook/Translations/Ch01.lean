-- English SHA-256: 02af4e6eba4088364c353c4de0a61fa6cd6cfb54ee493fe8bc425bdcbe512191
-- Terminology SHA-256: 8e85b4358d9ec4ca44a5afd4c86be0b7d423d1ccef43a96ab395a152b16947f7
import VersoManual
import ToyJaxBook.Disclosure

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "행렬과 식의 값" =>
%%%
tag := "ch01"
file := "chapter-01"
%%%

:::chapterGuide
*이 장에서.* 식과 그 식이 계산하는 값을 구별하고, 값을 손으로 계산하고, 두 번 전치하면 어떤 입력이든 되돌아온다는 것을 종이와 Lean으로 증명한다.

*선수 지식.* 0장.

*이어지는 내용.* 2장은 실패할 수 있는 행렬 덧셈을 더하고, 식이 어느 오류를 보고하는지 정한다.
:::

*Lean 4* · [이 장의 Lean 파일](lean/Ch01.html) · [전체 Lean 소스](lean/index.html) · 모듈 `Chapter01` · 실습·과제 10문항 (`C01-CALC`–`C01-ZERO`)

:::keyTerms
용어 :: 기호 / Lean :: 뜻 :: 첫 등장
행렬 :: $`m`, `Matrix` :: `rows`, `cols`, `entry : Fin rows → Fin cols → Int` 세 필드를 묶은 구조체 :: §1.1, §1.6
모양 :: $`r×c`, `shape` :: 원소와 독립적으로 기록되는 행 수와 열 수의 순서쌍 `(m.rows, m.cols)` :: §1.1
전치 :: $`τ(m)`, `transpose` :: 모양을 $`c×r`로 맞바꾸고 $`(i,j)`에서 $`(j,i)` 원소를 읽는 연산 :: §1.2
식 나무 :: $`e`, `Expr` :: 생성자 `.lit`, `.var`, `.trans`로 조립한 구문 나무 :: §1.3, §1.7
환경 :: $`ρ`, `Env` :: 모든 입력 이름에 행렬 하나씩을 대응시키는 함수 `String → Matrix` :: §1.3
:::

배열 컴파일러는 프로그램이 실행되기 전에 프로그램을 여러 번 재작성하며, 그동안 입력을 보지 못한다. 컴파일러가 식 $`T(T(x))`를 받았다고 하자. $`T`는 “전치하라”는 뜻이고 $`x`는 입력의 이름이며, 컴파일러는 이 식 대신 $`x`만 내보내고 싶다.

*컴파일러는 입력을 알기 전에 전치 두 개를 지워도 되는가?*

입력 몇 개로 시험해서는 답이 나지 않는다. 틀린 재작성도 우연히 고른 시험을 모두 통과할 수 있기 때문이다. 이 장에서는 식과 그 식이 계산하는 값을 떼어 놓고, 그 값을 등식 세 개로 정의한 다음, 모든 입력에서 $`T(T(e))`와 $`e`의 값이 같음을 종이와 Lean으로 증명한다.

:::figureDiagram "ch01-syntax-transpose"
구문 식 나무 `T(T(x))`와 의미 행렬 값 `τ(τ(A)) = A` 및 좌표 왕복 `(i, j) ↦ (j, i) ↦ (i, j)`의 분리.
:::

:::table +header
*
  * 비교 기준
  * 구문 (`Expr` 식 나무)
  * 의미 (`value ρ` 아래의 `Matrix` 값)
*
  * 나타내는 대상
  * 실행 전에 컴파일러가 저장하고 재작성하는 프로그램 구조
  * 환경 $`ρ`가 정해진 뒤 실제로 계산되는 수학적 행렬
*
  * 이중 전치
  * $`T(T(e)) \neq e` (식 나무 위에 `.trans` 생성자 두 마디가 더 있음)
  * $`\tau(\tau(m)) = m` (모양과 모든 좌표의 원소가 완전히 일치)
*
  * 실행 전의 모양
  * 변수 잎 $`x`는 환경 $`ρ`가 $`ρ(x)`를 주기 전까지 고유 모양이 없음
  * 모든 `Matrix` 값은 고정된 `(rows, cols)` 모양을 지님
*
  * 잘못된 패스가 깨뜨리는 것
  * `T` 하나만 남기는 `T(T(x)) → T(x)`는 문법은 맞지만 값이 틀어짐
  * §1.8의 반례 `fakeTranspose`는 모양 $`c×r`만 맞추고 모든 원소를 0으로 지움
:::

```lean -show
namespace Chapter01
```

# 행렬과 모양
%%%
tag := "matrices-and-shapes"
%%%

행렬 $`m`은 행의 수 $`r`, 열의 수 $`c`, 그리고 $`i<r`, $`j<c`인 모든 자연수 좌표 $`(i,j)`에 놓인 정수 $`m[i,j]`로 이루어진다. 번호는 0부터 세므로 $`m[1,0]`은 둘째 행의 첫째 원소다. 쌍 $`r×c`를 $`m`의 *모양*이라 한다. 두 행렬은 모양이 같고 모든 좌표의 원소가 같을 때 같다. 이 책의 원소는 모두 정수다.

책 전체에 행렬 둘이 따라다닌다. $`A`는 두 행 세 열이고 $`D`는 세 행 한 열이다. 두 행렬의 원소는 규칙을 따른다.

:::table +header
*
  * 이름
  * 모양
  * 행
  * 원소 규칙
*
  * $`A`
  * 2×3
  * \[−2, −1, 0\], \[1, 2, 3\]
  * $`A[i,j]=3i+j−2`
*
  * $`D`
  * 3×1
  * \[2\], \[1\], \[0\]
  * $`D[i,0]=2−i`
:::

규칙으로 표의 행을 다시 만들어 보자. $`A`의 두 원소는 다음과 같다.

$$`A[0,0]=3·0+0−2=−2,\qquad A[1,2]=3·1+2−2=3.`

첫째 행은 $`j=0,1,2`에서 $`−2,−1,0`이고 둘째 행은 $`1,2,3`이다. $`D`는 열이 하나여서 $`D[0,0]=2`, $`D[1,0]=1`, $`D[2,0]=0`이다. 모양은 원소와 별개의 정보다. 1.8절에서는 원소가 하나도 없어서 모양으로만 구별되는 행렬을 만난다.

# 전치를 손으로 따라가기
%%%
tag := "transpose-by-hand"
%%%

행렬의 *전치*는 행과 열을 맞바꾼다. $`m`이 $`r×c`이면 전치 $`τ(m)`은 $`c×r`이고, $`(i,j)`의 원소는 $`m`에서 맞바꾼 좌표 $`(j,i)`의 원소다. $`τ(A)`를 좌표 하나씩 읽어 보자. $`A`가 $`2×3`이므로 전치는 $`3×2`이고 $`i<3`, $`j<2`이다.

:::table +header
*
  * $`τ(A)`의 좌표
  * 읽는 자리
  * 값
*
  * (0,0)
  * $`A[0,0]`
  * −2
*
  * (0,1)
  * $`A[1,0]`
  * 1
*
  * (1,0)
  * $`A[0,1]`
  * −1
*
  * (1,1)
  * $`A[1,1]`
  * 2
*
  * (2,0)
  * $`A[0,2]`
  * 0
*
  * (2,1)
  * $`A[1,2]`
  * 3
:::

그래서 $`τ(A)`의 행은 \[−2, 1\], \[−1, 2\], \[0, 3\]이다. 한 번 더 전치하면 모양이 $`2×3`으로 돌아오고, 좌표 $`(i,j)`는 $`τ(A)`의 $`(j,i)`를 읽는다. 예를 들어 $`τ(τ(A))[0,1]`은 $`τ(A)[1,0]=−1`이고 $`τ(τ(A))[1,0]`은 $`τ(A)[0,1]=1`이다. 여섯 좌표를 모두 읽으면 $`A`의 행이 그대로 나온다.

원소 하나만 따라가도 같은 일이 보인다. $`A`의 둘째 행 첫째 열에 있는 1은 $`τ(A)`의 첫째 행 둘째 열로 가고, 두 번째 전치에서 제자리로 돌아온다. 좌표로 쓰면 $`(1,0)→(0,1)→(1,0)`이다. $`D`의 전치는 $`1×3`이고 $`τ(D)[0,j]=D[j,0]`이므로 행은 \[2, 1, 0\]이다. 한 번 더 전치하면 $`3×1` 열 $`D`로 돌아온다.

두 절에서 쓴 말을 정의 하나로 모은다.

*정의 1.1 (행렬, 모양, 전치).* 모양이 $`r×c`인 행렬 $`m`은 $`i<r`, $`j<c`인 모든 자연수 좌표에 정수 $`m[i,j]`를 준다. 이 행렬의 전치 $`τ(m)`은 모양이 $`c×r`이고 $`τ(m)[i,j]=m[j,i]`인 행렬이다.

이 정의에는 조건이 숨어 있다. 맞바꾼 좌표 $`(j,i)`가 $`m`의 좌표여야 한다. 다음 보조정리는 이 조건이 늘 성립한다고 말한다.

*보조정리 1.2 (전치의 좌표).* $`(i,j)`가 $`τ(m)`의 좌표이면 $`(j,i)`는 $`m`의 좌표이고 $`τ(m)[i,j]=m[j,i]`이다.

_증명._ $`m`을 $`r×c`라 하자. $`τ(m)`은 $`c×r`이므로 $`i<c`이고 $`j<r`이다. 이것이 바로 $`(j,i)`가 $`m`의 좌표일 조건이다. 등식은 정의 1.1 그대로다. □

작은 보조정리지만 §1.5의 증명이 두 번 쓴다.

# 식과 환경
%%%
tag := "expressions-and-environments"
%%%

컴파일러가 받는 것은 계산 결과가 아니라 계산을 적은 글이다. 전치 두 개가 붙어 있다는 것을 알아차리려면 식의 꼴을 읽어야 하므로, 식은 데이터로 적는다. 이 장의 식은 세 가지다. *리터럴* $`⟨m⟩`은 행렬 $`m`을 담고, *변수* $`x`는 이름이며, 전치 $`T(e)`는 “식 $`e`를 전치하라”는 뜻이다. $`T(T(x))`를 나무로 그리면 다음과 같다.

```
T
└─ T
   └─ x
```

식은 유한한 나무이고, 값은 그 나무를 읽어 낸 결과다. 4장이 이 나무를 재작성하므로 값만이 아니라 나무를 그대로 둔다. 값만으로는 $`T(T(x))`와 $`x`가 어떤 입력에서 같은 값을 내는지 확인할 수는 있어도, $`T(T(x))`에 전치가 두 개 있다는 것은 볼 수 없다. 반대 방향의 차이도 있다. 리터럴 $`⟨A⟩`와 변수 $`x`는 다른 나무다. $`x`의 입력이 $`A`여서 둘 다 값 $`A`를 내더라도 그렇다.

이름 $`x`가 어떤 행렬인지는 식에 적혀 있지 않다. 이름에 행렬을 주는 것은 *환경*이다.

*정의 1.3 (식과 환경).* 식은 $`e ::= ⟨m⟩ \mid x \mid T(e)`로 만든 유한한 나무다. 여기서 $`m`은 행렬이고 $`x`는 이름이다. 환경 $`ρ`는 모든 이름에 행렬 하나를 주는 함수다.

이름에는 정해진 모양이 없고, 환경이 행렬을 정해 줄 때 모양이 생긴다. 책 전체에서 환경 둘을 쓴다. $`ρ_A`는 $`x`에 $`A`를, 다른 모든 이름에 $`D`를 준다. $`ρ_D`는 모든 이름에 $`D`를 준다. 이 장은 이름 $`x`만 쓰지만 2장부터는 $`y`도 쓴다. 다음 표는 식 몇 개를 나무를 읽는 법과 함께 보인다.

:::table +header
*
  * 식
  * 읽는 법
  * $`ρ_A`에서 값의 모양
*
  * $`x`
  * 이름 하나. 잎이다.
  * 2×3
*
  * $`⟨D⟩`
  * 행렬 $`D`를 담은 리터럴. 잎이다.
  * 3×1
*
  * $`T(x)`
  * $`x`를 전치하라.
  * 3×2
*
  * $`T(T(x))`
  * $`x`를 전치한 것을 다시 전치하라.
  * 2×3
*
  * $`T(⟨D⟩)`
  * 리터럴 $`D`를 전치하라.
  * 1×3
:::

# 식의 값
%%%
tag := "value-of-an-expression"
%%%

식의 값은 나무의 잎에서 뿌리로 올라가며 계산한다. 리터럴의 값은 그 행렬이고, 변수의 값은 환경이 그 이름에 준 행렬이다. 전치의 값은 자식의 값을 전치한 행렬이다.

*정의 1.4 (식의 값).* 환경 $`ρ`에서 식 $`e`의 값 $`v_ρ(e)`는 다음 세 등식으로 정한다.

$$`v_ρ(⟨m⟩)=m,\qquad v_ρ(x)=ρ(x),\qquad v_ρ(T(e))=τ(v_ρ(e))`

셋째 등식은 “$`T(e)`의 값을 구하려면 $`e`의 값을 구해 전치한다”로 읽는다. $`ρ_A`에서 $`T(T(x))`를 계산하면, 바깥 $`T`는 $`T(x)`의 값이 필요하고 그 값은 다시 $`x`의 값이 필요하다. 계산은 잎에서 시작해 한 겹씩 올라간다.

$$`v_{ρ_A}(T(T(x)))=τ(v_{ρ_A}(T(x)))=τ(τ(v_{ρ_A}(x)))=τ(τ(A))=A`

부분식마다, 두 환경에서 같은 계산을 하면 아래 표가 된다.

:::table +header
*
  * 부분식
  * $`ρ_A`에서의 값
  * $`ρ_D`에서의 값
*
  * $`x`
  * $`A`, 2×3
  * $`D`, 3×1
*
  * $`T(x)`
  * $`τ(A)`, 3×2, \[−2, 1\], \[−1, 2\], \[0, 3\]
  * $`τ(D)`, 1×3, \[2, 1, 0\]
*
  * $`T(T(x))`
  * $`τ(τ(A))=A`
  * $`τ(τ(D))=D`
:::

이 정의는 일부러 하나를 단순하게 했다. 모든 식이 값을 낸다. 2장은 두 쪽의 모양이 다르면 실패하는 덧셈을 더한다. 거기서는 값이 오류일 수도 있는 결과로 바뀐다.

다음 절에 필요한 점이 하나 더 있다. $`v_ρ(T(e))`는 $`e`가 어떤 나무인지와 상관없이 값 $`v_ρ(e)`로만 정해진다. $`e`가 변수이든 전치가 열 겹 쌓인 식이든 그 값은 행렬 하나다.

# 두 전치의 상쇄
%%%
tag := "two-transposes-cancel"
%%%

이제 이 장의 질문에 답하는 정리를 쓸 수 있다. (가)는 행렬의 진술, (나)는 식의 진술이며 (나)는 (가)에서 나온다.

:::annotatedFormula
$`v_\rho(T(T(e))) \;=\; \tau(v_\rho(T(e))) \;=\; \tau(\tau(v_\rho(e))) \;=\; v_\rho(e)`

*구문에서 의미로의 전개 (`value_trans` 두 번)*: 식 나무 바깥의 `.trans` 생성자 두 마디를 벗겨 행렬 전치 함수 $`\tau`의 두 번 적용으로 바꾼다.

*의미론적 핵심 (`transpose_twice`)*: 부분식 $`e`가 어떤 식 나무이든 $`m = v_\rho(e)`는 단일 행렬이므로, 모양이 두 번 뒤집혀 제자리로 오고($`r\times c \mapsto c\times r \mapsto r\times c`) 원소 함수도 두 번 뒤집혀 원래 함수로 돌아온다($`f\ i\ j \mapsto f\ j\ i \mapsto f\ i\ j`).
:::

*증명 전략.* 정리 1.5를 순수한 행렬 법칙 (가)와 식에 관한 따름정리 (나)로 나눈다. (가)에서는 임의의 행렬 `m`을 `cases m`으로 세 필드 `⟨rows, cols, entry⟩`로 분해하면 `transpose`를 두 번 펼친 결과가 정의 계산(`rfl`)만으로 `rows`, `cols`, `fun i j => entry i j`를 그대로 복원한다. (나)에서는 식 나무 `e`에 대한 귀납이 전혀 필요 없다. `value ρ (.trans e)`가 `e`의 내부 구문이 아니라 단일 행렬 값 `value ρ e`에만 의존하므로, `value_trans`로 두 번 재작성하면 목표가 즉시 (가)로 환원된다.

*정리 1.5 (두 전치의 상쇄).* (가) 모든 행렬 $`m`에 대해 $`τ(τ(m))=m`이다. (나) 모든 환경 $`ρ`와 모든 식 $`e`에 대해 $`v_ρ(T(T(e)))=v_ρ(e)`이다.

두 행렬은 모양이 같고 모든 좌표의 원소가 같을 때 같다. 그래서 (가)의 증명은 두 단계다.

_증명 (가), 단계 1: 모양이 돌아온다._ $`m`이 $`r×c`이면 $`τ(m)`은 $`c×r`이고 $`τ(τ(m))`은 다시 $`r×c`이다.

_단계 2: 원소가 돌아온다._ $`m`의 좌표 $`(i,j)`를 잡는다. 보조정리 1.2를 $`τ(m)`에 한 번, $`m`에 한 번 쓰면 두 등식

$$`τ(τ(m))[i,j]=τ(m)[j,i]=m[i,j]`

을 얻고, 거쳐 가는 좌표가 모두 있다는 것도 보조정리가 보장한다. 좌표는 $`(i,j)→(j,i)→(i,j)`로 갔다가 돌아온다. 모양이 같고 원소가 같으므로 $`τ(τ(m))=m`이다. □

§1.2에서 읽은 $`A`의 여섯 좌표는 이 증명의 한 사례다. 증명은 $`A`의 원소를 쓰지 않고 모양과 $`τ`의 정의만 썼다. 그래서 같은 증명이 $`D`에도, 원소가 백만 개인 행렬에도 그대로 읽힌다.

_증명 (나)._ $`ρ`와 $`e`를 고정하고 $`m=v_ρ(e)`라 하자. 나무 $`e`가 얼마나 크든 $`m`은 행렬 하나다. 정의 1.4의 셋째 등식을 두 번 쓰고 (가)를 쓰면

$$`v_ρ(T(T(e)))=τ(v_ρ(T(e)))=τ(τ(v_ρ(e)))=τ(τ(m))=m`

이고, $`m`은 $`v_ρ(e)`이다. □

(나)의 증명은 $`e`의 꼴로 경우를 나누지도, $`e`로 귀납하지도 않는다. $`T(e)`의 값이 $`e`의 값에만 달렸다는 §1.4의 사실 하나만 쓴다. 따라서 장의 질문의 답은 “된다”다. 컴파일러는 입력을 모르는 채 $`T(T(e))`를 $`e`로 바꿀 수 있고, 그 결과에 정리를 다시 쓸 수도 있다. $`T(T(T(T(x))))`는 $`T(T(x))`의 값을 내고, 이 값은 다시 $`x`의 값이다. 세 겹은 한 겹으로만 줄어든다. $`T(T(T(e)))`는 $`T(e)`의 값을 낸다. 연습 [C01-GOAL](chapter-01/index.html#C01-GOAL)과 [C01-VALUE](chapter-01/index.html#C01-VALUE)가 이 사실을 행렬과 식에서 증명한다.

# Lean의 행렬과 전치
%%%
tag := "matrices-in-lean"
%%%

이제 §1.1과 §1.2의 정의를 0장의 도구로 Lean에 옮긴다. 행렬은 필드 세 개를 가진 구조체다. 행의 수, 열의 수, 그리고 좌표를 받아 그 자리의 정수를 돌려주는 함수 `entry`다.

```lean
structure Matrix where
  rows : Nat
  cols : Nat
  entry : Fin rows → Fin cols → Int
```

`Fin n`은 $`n`보다 작은 자연수의 타입이다. 값 `i : Fin n`은 자연수 `i.val`과 `i.val < n`의 증명을 함께 담는다. `entry`의 두 좌표는 타입이 `Fin rows`와 `Fin cols`이므로, `entry`는 범위 안의 좌표에만 적용된다. 정의 1.1의 조건 $`i<r`, $`j<c`가 타입의 일부가 되었다. 숫자 리터럴은 사정이 다르다. Lean은 `(5 : Fin 3)`을 3으로 나눈 나머지 `2`로 읽고 오류를 내지 않는다. 행의 목록이었다면 길이가 다른 행이 섞일 수 있지만, 이 구조체에서는 그럴 수 없다. 모양은 두 필드에서 바로 읽히며, 2장은 이 두 필드를 오류에 기록한다.

전치와 모양은 한 줄씩이다. `fun i j => …`는 이름 없이 쓴 함수다. 여기서는 전치의 좌표를 받아 `m`의 맞바꾼 좌표를 읽는다. 정의 1.1과 같다.

```lean
def transpose (m : Matrix) : Matrix :=
  ⟨m.cols, m.rows, fun i j => m.entry j i⟩
```

```lean
def shape (m : Matrix) : Nat × Nat := (m.rows, m.cols)
```

`entry`가 함수이므로 Lean은 `Matrix`를 그대로 출력하지 못한다. `toRows`는 모든 행 번호와 열 번호를 차례로 읽어 정수 목록의 목록을 만든다. `view`는 그 목록에 모양을 붙인다.

```lean
def toRows (m : Matrix) : List (List Int) :=
  (List.finRange m.rows).map fun i => (List.finRange m.cols).map (m.entry i)
```

```lean
def view (m : Matrix) : (Nat × Nat) × List (List Int) := (shape m, toRows m)
```

$`A`와 $`D`는 아래의 `sample`과 `column`이다. `sample`은 `3 * i.val + j.val`을 `Int.ofNat`으로 정수로 바꾼 다음 2를 뺀다.

```lean
def sample : Matrix :=
  ⟨2, 3, fun i j => Int.ofNat (3 * i.val + j.val) - 2⟩
```

```lean
def column : Matrix :=
  ⟨3, 1, fun i _ => 2 - Int.ofNat i.val⟩
```

순서가 중요하다. `natSample`처럼 자연수에서 먼저 빼면 $`0−2`가 0이 되어 첫 행이 \[0, 0, 0\]으로 나온다. Lean은 아무 경고 없이 틀린 행렬을 만들므로, 행렬을 정의할 때마다 `#eval view …`로 원소 몇 개를 읽어 본다.

```lean (name := natSub)
def natSample : Matrix := ⟨2, 3, fun i j => Int.ofNat (3 * i.val + j.val - 2)⟩

#eval view natSample
```

```leanOutput natSub
((2, 3), [[0, 0, 0], [1, 2, 3]])
```

이 장의 파일을 지금 한 번 실행해 두면 좋다. 실습 폴더([서문](preface/index.html#preface-setup) 참고)에서 `lake env lean Chapter01/Core.lean`을 실행하면 이 장의 기대 출력이 위의 줄부터 차례로 나온다.

```lean (name := matrices)
def A : Matrix := sample
def D : Matrix := column
```

보조정리 1.2는 `transpose_entry`다. `transpose`를 펼치면 양변이 같은 항이므로 `rfl`이 증명한다. 좌표 조건은 타입으로 옮겨 갔다. `i : Fin m.cols`와 `j : Fin m.rows`가 정확히 `transpose m`의 좌표다.

```lean
theorem transpose_entry (m : Matrix) (i : Fin m.cols) (j : Fin m.rows) :
    (transpose m).entry i j = m.entry j i := by
  rfl
```

정리 1.5 (가)는 `transpose_twice`다. 0장에서 `cases s`는 쌍을 두 성분으로 풀었다. 여기서 `cases m`은 구조체 `m`을 세 필드로 풀고, 필드에 `r`, `c`, `f`라는 이름을 붙인다.

```lean
theorem transpose_twice (m : Matrix) : transpose (transpose m) = m := by
  cases m with
  | mk r c f => rfl
```

다음 표는 `cases m` 앞뒤의 목표다. Lean은 구조체 값을 `{ rows := r, … }`처럼 필드 이름과 함께 쓴다.

:::table +header
*
  * 증명의 지점
  * 가정
  * 목표
*
  * `by` 다음
  * `m : Matrix`
  * `⊢ transpose (transpose m) = m`
*
  * `cases m` 다음
  * `r c : Nat`, `f : Fin r → Fin c → Int`
  * `⊢ transpose (transpose { rows := r, cols := c, entry := f }) = { rows := r, cols := c, entry := f }`
:::

`cases m` 다음에는 양변이 같은 구조체로 계산되고, `rfl`이 종이 증명의 두 단계를 한꺼번에 확인한다. 두 번 맞바꾸면 `r`과 `c`가 제자리로 돌아오는 것이 단계 1이다. 원소 함수가 `fun i j => f i j`가 되고 Lean이 이것을 `f`와 같게 보는 것이 단계 2다. `cases m` 없이 `rfl`만으로도 통과하는 이유는 1.8절에서 설명한다.

# Lean의 식과 값
%%%
tag := "values-in-lean"
%%%

정의 1.3의 세 꼴은 귀납 타입 `Expr`의 세 생성자가 된다. `trans`의 자식도 `Expr`이므로 어떤 크기의 유한한 나무든 만들 수 있다. 환경은 이름에서 행렬로 가는 함수이고, `abbrev`가 이 타입에 짧은 이름 `Env`를 붙인다.

```lean (name := Expr)
inductive Expr where
  | lit (matrix : Matrix)
  | var (name : String)
  | trans (child : Expr)
```

```lean (name := Env)
abbrev Env := String → Matrix
```

정의 1.4의 세 등식은 `value`의 세 줄이 된다. 패턴 매칭이 식을 만든 생성자에 따라 줄을 고른다. 셋째 줄은 자식에 대해 `value`를 부르므로 이 정의는 구조적 재귀이고, Lean은 정의가 끝난다는 것을 안다. 세 등식은 정리이기도 하다. 그 증명은 `by` 없이 `:=` 바로 뒤에 쓴 `rfl`이며, 이처럼 타입이 명제인 항을 *증명 항*이라 한다.

```lean (name := value)
def value (ρ : Env) : Expr → Matrix
  | .lit m => m
  | .var x => ρ x
  | .trans e => transpose (value ρ e)
```

```lean (name := value_eqs)
theorem value_lit (ρ : Env) (m : Matrix) : value ρ (.lit m) = m := rfl

theorem value_var (ρ : Env) (x : String) : value ρ (.var x) = ρ x := rfl

theorem value_trans (ρ : Env) (e : Expr) :
    value ρ (.trans e) = transpose (value ρ e) := rfl
```

0장에서처럼 Lean이 타입을 알 때는 생성자 앞에 점을 붙여 쓸 수 있다. `.trans (.var "x")`는 `Expr.trans (Expr.var "x")`의 줄임이다. 환경 $`ρ_A`와 $`ρ_D`는 함수 `inputs` 하나로 만든다. `inputs`는 이름 `"x"`에 첫째 인자를, 다른 모든 이름에 둘째 인자를 준다.

```lean (name := inputs)
def inputs (x y : Matrix) : Env :=
  fun name => if name == "x" then x else y

def ρA : Env := inputs A D
def ρD : Env := inputs D D
```

식 `doubleT`는 $`T(T(x))`이다. 두 환경에서의 값은 §1.4 표의 끝줄과 같다.

```lean (name := doubleT)
def doubleT : Expr := .trans (.trans (.var "x"))
```

```lean (name := evalDoubleT)
#eval view (value ρA doubleT)
#eval view (value ρD doubleT)
```

```leanOutput evalDoubleT
((2, 3), [[-2, -1, 0], [1, 2, 3]])
```

```leanOutput evalDoubleT
((3, 1), [[2], [1], [0]])
```

이것은 두 환경의 값일 뿐이다. 정리 1.5 (나)는 모든 환경을 다루며, Lean 증명은 §1.5의 등식 사슬을 그대로 따른다. 셋째 등식 `value_trans`로 두 번 고쳐 쓰고, (가)로 한 번 고쳐 쓴다. 종이의 $`m=v_ρ(e)`는 Lean에서 `value ρ e`다.

```lean (name := value_trans_trans)
theorem value_trans_trans (ρ : Env) (e : Expr) :
    value ρ (.trans (.trans e)) = value ρ e := by
  rw [value_trans, value_trans, transpose_twice]
```

다음 표는 세 번의 고쳐 쓰기에서 목표가 어떻게 바뀌는지 보인다. Lean은 `.trans (.trans e)`를 `e.trans.trans`로 보여 주지만 같은 식이다.

:::table +header
*
  * 단계
  * 목표
  * 종이의 등식
*
  * 시작
  * `⊢ value ρ e.trans.trans = value ρ e`
  * $`v_ρ(T(T(e)))=v_ρ(e)`
*
  * 첫 `value_trans` 다음
  * `⊢ transpose (value ρ e.trans) = value ρ e`
  * $`v_ρ(T(T(e)))=τ(v_ρ(T(e)))`
*
  * 둘째 `value_trans` 다음
  * `⊢ transpose (transpose (value ρ e)) = value ρ e`
  * $`τ(v_ρ(T(e)))=τ(τ(v_ρ(e)))`
*
  * `transpose_twice` 다음
  * `⊢ value ρ e = value ρ e`, `rfl`로 닫힌다
  * $`τ(τ(m))=m`, 정리 1.5 (가)
:::

첫 고쳐 쓰기는 패턴 `value ?ρ (.trans ?e)`와 맞는 가장 바깥 자리에 적용되고, 거기서 `?e`는 `.trans e`다. 새 목표에도 `value ρ e.trans`가 남아 있으므로 같은 등식을 한 번 더 쓸 수 있다. §1.4에서 말한 점이 여기서도 보인다. `value`의 셋째 줄은 `value ρ e`만 쓰므로 증명에서 `e`로 경우를 나눌 필요가 없다.

# 더 나아가기
%%%
tag := "ch01-going-further"
%%%

이 장의 본 줄기는 끝났다. 이 절에서는 곁가지 셋을 다룬다. 틀린 재작성을 드러내는 입력, 원소가 없는 행렬, 그리고 `transpose_twice`의 증명에서 `cases m`이 하는 일이다.

## 가짜 최적화를 드러내는 입력
%%%
tag := "fake-transpose"
%%%

전치를 하나만 지워 $`T(T(x))`를 $`T(x)`로 바꾸는 가짜 최적화가 있다고 하자. 이 변환이 옳으려면 모든 입력 $`m`에서 $`τ(m)=m`이어야 한다. 입력 셋으로 시험한다. $`A` 말고 $`2×2` 행렬 둘을 더 쓴다. $`P[i,j]=i+j`여서 $`P`의 행은 \[0, 1\], \[1, 2\]이다. $`Q[i,j]=2i+j`여서 $`Q`의 행은 \[0, 1\], \[2, 3\]이다.

:::table +header
*
  * 입력 $`m`
  * $`T(T(x))`의 값
  * $`T(x)`의 값
  * 두 값은
*
  * $`P`
  * 2×2, \[0, 1\], \[1, 2\]
  * 2×2, \[0, 1\], \[1, 2\]
  * 같다. 가짜 변환이 들키지 않는다.
*
  * $`A`
  * 2×3, \[−2, −1, 0\], \[1, 2, 3\]
  * 3×2, \[−2, 1\], \[−1, 2\], \[0, 3\]
  * 모양이 다르다.
*
  * $`Q`
  * 2×2, \[0, 1\], \[2, 3\]
  * 2×2, \[0, 2\], \[1, 3\]
  * 모양은 같고 좌표 $`(0,1)`의 원소가 1과 2로 다르다.
:::

$`P`만으로 시험했다면 가짜 최적화도 통과했다. $`P[i,j]=P[j,i]`라서 두 값이 같기 때문이다. $`A`에서는 두 값의 모양이 다르고, $`Q`에서는 모양은 같지만 원소 하나가 다르다. 표의 세 줄은 모두 정리 1.5로 설명된다. 가짜 최적화가 옳다면 (나)에 따라 모든 $`m`에서 $`τ(m)=m`이어야 한다. 정사각이 아닌 행렬은 모두 이를 어기고, 정사각인 $`Q`도 $`Q[0,1]=1`과 $`τ(Q)[0,1]=Q[1,0]=2`가 달라서 어긴다. 반례 하나는 변환을 반박하지만, 통과한 입력이 아무리 많아도 변환이 옳다는 증명은 되지 않는다.

Lean에서 `twice m`은 모든 이름에 `m`을 주는 환경에서 $`T(T(x))`의 값이고, `once m`은 $`T(x)`의 값이다. 출력의 각 줄이 표의 한 줄이다.

```lean (name := trialMatrices)
def P : Matrix := ⟨2, 2, fun i j => Int.ofNat (i.val + j.val)⟩
def Q : Matrix := ⟨2, 2, fun i j => Int.ofNat (2 * i.val + j.val)⟩
```

```lean (name := trial)
def twice (m : Matrix) : (Nat × Nat) × List (List Int) :=
  view (value (fun _ => m) doubleT)

def once (m : Matrix) : (Nat × Nat) × List (List Int) :=
  view (value (fun _ => m) (.trans (.var "x")))

#eval [twice P, once P]
#eval [twice A, once A]
#eval [twice Q, once Q]
```

```leanOutput trial
[((2, 2), [[0, 1], [1, 2]]), ((2, 2), [[0, 1], [1, 2]])]
```

```leanOutput trial
[((2, 3), [[-2, -1, 0], [1, 2, 3]]), ((3, 2), [[-2, 1], [-1, 2], [0, 3]])]
```

```leanOutput trial
[((2, 2), [[0, 1], [2, 3]]), ((2, 2), [[0, 2], [1, 3]])]
```

명령 `#guard`는 이런 관찰을 검사로 바꾼다. Lean이 파일을 검사할 때 참·거짓 식을 계산하고, 값이 `false`이면 오류를 낸다. 아래 세 줄은 아무 출력 없이 통과한다. `.1`과 `.2`는 모양과 행이다.

```lean
#guard once P == twice P
#guard (once A).1 != (twice A).1
#guard (once Q).1 == (twice Q).1 && (once Q).2 != (twice Q).2
```

## 원소가 없는 행렬
%%%
tag := "empty-matrices"
%%%

모양의 행이나 열이 0개일 수도 있다. 다음 진술이 참인지 먼저 예측하고 읽자.

1. 모든 행렬 $`m`에 대해 $`τ(m)`과 $`m`의 모양이 같다.
1. 모든 정사각 행렬 $`m`에 대해 $`τ(m)=m`이다.
1. 원소가 하나도 없는 두 행렬 $`Z_{0×3}`과 $`Z_{3×0}`은 같다.
1. $`τ(τ(m))=m`은 원소가 하나도 없는 행렬에서도 성립한다.

넷째만 참이다. $`A`가 첫째를, $`Q`가 둘째를 반박한다. 셋째는 두 행렬 모두 원소가 없어도 모양 $`0×3`과 $`3×0`이 달라서 거짓이다. 넷째는 증명의 단계 2에서 확인할 좌표가 없고 단계 1이 여전히 모양을 돌려주므로 참이다. 구체적으로 $`τ(Z_{0×3})=Z_{3×0}`이고 $`τ(Z_{3×0})=Z_{0×3}`이다.

Lean에서 행이 0개인 행렬의 원소 함수는 `Fin 0`의 값을 받아야 하는데, 그런 값은 없다. `i.elim0`은 그런 값이 있으면 무엇이든 만들 수 있다는 뜻이다. 아래 마지막 줄은 $`τ(Z_{0×3})`을 계산한다.

```lean (name := emptyMatrices)
def Z03 : Matrix := ⟨0, 3, fun i _ => i.elim0⟩
def Z30 : Matrix := ⟨3, 0, fun _ j => j.elim0⟩
def Z00 : Matrix := ⟨0, 0, fun i _ => i.elim0⟩

#eval view Z03
#eval view Z30
#eval view Z00
#eval view (transpose Z03)
```

```leanOutput emptyMatrices
((0, 3), [])
```

```leanOutput emptyMatrices
((3, 0), [[], [], []])
```

```leanOutput emptyMatrices
((0, 0), [])
```

```leanOutput emptyMatrices
((3, 0), [[], [], []])
```

행 목록으로는 $`Z_{0×3}`과 $`Z_{0×0}`이 둘 다 빈 목록이고, 모양만이 둘을 가른다. §1.1에서 모양을 원소와 별개의 정보라고 강조한 이유가 이것이다.

## `cases m`이 하는 일
%%%
tag := "structure-equality"
%%%

Lean은 `transpose_twice`를 `cases m` 없이 `rfl`만으로도 받아들인다. 구조체 값을 그 필드로 다시 조립한 값을 원래 값과 같게 보기 때문이다. 그래도 `cases m`을 두는 것은 Lean 한 줄을 종이 증명의 “$`m`을 필드로 쓴다”는 단계에 맞추기 위해서다. 따라서 “모양과 원소가 같으면 행렬이 같다”는 단계는 여기서 Lean이 쓰는 보조정리가 아니다. 이것을 보조정리로 세우려면 먼저 `rows`와 `cols`의 등식이 필요하다. 그 전에는 두 `entry` 함수의 타입부터 다르다.

# 요약
%%%
tag := "ch01-summary"
number := false
%%%

이 장의 번호 붙은 정의와 정리:

:::table +header
*
  * 번호
  * 진술
  * Lean 이름
*
  * 정의 1.1
  * 행렬, 모양, 전치
  * `Matrix`, `shape`, `transpose`
*
  * 보조정리 1.2
  * 전치의 $`(i,j)` 원소는 $`(j,i)` 원소다.
  * `transpose_entry`
*
  * 정의 1.3
  * 식과 환경
  * `Expr`, `Env`
*
  * 정의 1.4
  * 식의 값
  * `value`
*
  * 정리 1.5
  * 두 전치는 상쇄된다. (가)는 행렬, (나)는 식에 대해.
  * `transpose_twice`, `value_trans_trans`
:::

이 장에서 쓴 Lean 구성 요소, 절 순서대로:

:::table +header
*
  * 구성 요소
  * 하는 일
*
  * `Fin n`, `i.val`
  * `n`보다 작은 자연수. `i.val`은 `i`에 든 수이고 `n`보다 작다.
*
  * `Int`, `Int.ofNat`
  * 정수. 뺄셈 전에 자연수를 정수로 바꾼다.
*
  * `fun x => …`
  * 행렬의 원소 함수처럼 이름 없는 함수를 쓴다.
*
  * 함수 필드를 가진 구조체
  * `entry`처럼 필요할 때 계산하는 데이터를 담는다. `#eval`로 출력하려면 `view` 같은 변환이 필요하다.
*
  * `cases m with | mk r c f`
  * 구조체를 이름 붙인 필드로 푼다.
*
  * `abbrev`, `.trans (.var "x")`
  * 0장에서 본 것. 타입에 짧은 이름을 붙이고, 타입을 알 때 생성자 앞에 점을 찍어 쓴다.
*
  * `#guard`
  * 파일을 검사할 때 참·거짓 식을 확인한다.
*
  * `i.elim0`
  * 있을 수 없는 `Fin 0`의 값으로 무엇이든 만든다.
:::

::::proofExercise "칠판 종합 연습 — 홀수·짝수 전치 탑 줄이기와 모양·대각선만 보는 반례 반박"
1. `e`에 대한 귀납 없이 정리 1.5 (나)만 써서 $`v_\rho(T^5(e))`를 가장 작은 동치 식으로 줄이고, 왜 $`2\times 3` 행렬 $`A` 위에서 $`v_\rho(e)`까지 줄어들 수 없는지 설명하라. 2. $`r\times c`를 $`c\times r`로 바꾸되 $`i = j`인 대각선 원소만 남기고 나머지를 $`0`으로 채우는 잘못된 함수 `diagKeep`이 있다고 하자. 모양 검사와 대각선 원소 검사는 통과하지만 `diagKeep(diagKeep(m)) = m`을 반박하는 $`2\times 2` 반례 행렬을 하나 제시하라.

1. 바깥에서부터 인접한 전치 쌍을 묶어 소거하면 $`v_\rho(T(T(T(T(T(e)))))) = v_\rho(T(T(T(e)))) = v_\rho(T(e))`가 된다. $`\rho_A`에서 $`e = x`로 두면 $`v_{\rho_A}(T(x)) = \tau(A)`는 모양이 $`3\times 2`인 반면 $`v_{\rho_A}(x) = A`는 모양이 $`2\times 3 \neq 3\times 2`이므로 같을 수 없다.
2. 두 행이 $`[1, 5]`와 $`[0, 2]`인 $`2\times 2` 행렬 $`M`을 잡으면, `diagKeep` 전후에 모양은 똑같이 $`2\times 2`이고 대각선 원소 $`1`과 $`2`도 그대로 남지만 비대각선 원소 $`M[0,1] = 5`가 $`0`으로 지워진다. 따라서 `diagKeep`을 두 번 적용한 결과는 행이 $`[1, 0], [0, 2] \neq M`이 된다. 모든 좌표 $`(i, j)`의 원소를 확인해야만 정리 1.5가 보장된다!
::::

# 더 읽을거리
%%%
tag := "ch01-further"
number := false
%%%

* 자매 교재 _Programming Languages_(「프로그래밍 언어」) 온라인판, [1장 「산술식」](https://maokami.github.io/programming-languages/chapter-01/index.html) (2026-12-17 열람). 정수 식을 나무로 적고 그 값을 재귀로 읽는다. 이 장은 같은 설계를 행렬로 옮겼다.
* Lean의 수학 라이브러리 Mathlib은 행과 열의 번호가 타입인 함수로 행렬을 나타낸다. 모듈 `Mathlib.LinearAlgebra.Matrix.Defs`의 정리 `Matrix.transpose_transpose`([문서](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/Defs.html#Matrix.transpose_transpose), 2026-12-17 열람)가 정리 1.5 (가)다. 이 장은 2장이 오류에 모양을 담아야 하므로 모양을 두 필드로 둔다.
* Jeremy Avigad, Leonardo de Moura, Soonho Kong, Sebastian Ullrich, _Theorem Proving in Lean 4_, Lean 4용 온라인판, [「Structures and Records」](https://lean-lang.org/theorem_proving_in_lean4/Structures-and-Records/) 장.

# 연습
%%%
tag := "ch01-exercises"
number := false
%%%

연습 문제마다 종이 부분과 Lean 부분이 있다. 종이에서 먼저 계산하거나 논증한 뒤 시작 파일의 `sorry`를 채운다. 시작 파일을 새 이름으로 복사해 복사본을 고치고 확인 명령을 실행한다. 고치지 않은 시작 파일은 `sorry` 때문에 실패하고, 답이 맞으면 PASS로 끝나는 줄이 출력된다. 아래 두 줄은 실습 폴더로 들어가 한 번 빌드한다. 그다음 문제마다 복사 줄과 확인 줄이 따로 있다.

```
cd pilot
lake build
```

`cp -n`은 이미 있는 파일을 덮어쓰지 않는다. PowerShell에서는 복사 줄을 `Copy-Item 원본 사본`으로 바꾸고 새 파일 이름을 쓴다.

## C01-CALC · 열 하나를 전치하기 ★
%%%
tag := "C01-CALC"
%%%

$`D`의 전치 $`τ(D)`를 종이에서 먼저 계산한다. 모양과 행 목록을 `ex1`에 적고, Lean이 계산한 `view (transpose D)`가 `ex1`과 같다는 정리 `ex1_check`를 증명한다. `ex1`의 형식은 `view`의 출력과 같다. 모양(행의 수, 열의 수)과 행의 목록이다.

```
cp -n exercises/01/C01-CALC.lean MyC01Calc.lean
python3 check_exercise.py C01-CALC MyC01Calc.lean
```

힌트: $`D`는 $`3×1`이다. 전치하면 모양이 무엇이 되고, $`τ(D)[0,j]`는 $`D`의 어느 원소를 읽는가?

[풀이 ↓](chapter-01/index.html#sol-C01-CALC)

## C01-PROBE · 가짜 전치를 드러내는 입력 ★
%%%
tag := "C01-PROBE"
%%%

$`T(T(x))`를 $`T(x)`로 바꾸는 가짜 최적화를 시험한다. §1.8의 `twice m`은 입력 `m`에서 $`T(T(x))`의 값, `once m`은 $`T(x)`의 값이며 둘 다 `view` 형식이다. 아래 세 입력을 직접 고르고, 입력마다 두 값을 종이에서 먼저 계산해 `p₁`, `p₂`, `p₃`에 적는다. 쌍의 첫째는 `once`의 값, 둘째는 `twice`의 값이다.

1. 가짜 변환이 들키지 않는 입력 `m₁`. 본문의 `P`는 쓰지 않는다.
1. 모양으로 들키는 입력 `m₂`.
1. 모양은 같고 원소로 들키는 입력 `m₃`.

종이에서는 세 쌍의 두 값을 비교해, 첫째 쌍은 같고 둘째 쌍은 모양이 다르며 셋째 쌍은 모양이 같지만 어느 좌표 한 쌍에서 원소가 다름을 확인한다. 원소가 다른 좌표는 $`τ(m_3)[i,j]=m_3[j,i]`로 설명한다. Lean에서는 정리 `probe₁`, `probe₂`, `probe₃`가 계산이 맞는지 확인하고, 확인 명령은 세 입력이 요구한 방식으로 가짜를 드러내는지도 본다.

```
cp -n exercises/01/C01-PROBE.lean MyC01Probe.lean
python3 check_exercise.py C01-PROBE MyC01Probe.lean
```

힌트: 어떤 행렬이 $`τ(m)=m`을 만족하는가? 정사각이 아닌 행렬은 무엇으로 들키는가? 같은 모양에서 원소로 들키려면 어느 두 좌표의 원소가 달라야 하는가?

[풀이 ↓](chapter-01/index.html#sol-C01-PROBE)

## C01-GOAL · 세 번의 전치 ★
%%%
tag := "C01-GOAL"
%%%

정리 1.5 (가)를 쓸 자리를 하나 골라 세 번의 전치를 한 번으로 줄인다. 종이에서는 $`τ(τ(τ(m)))=τ(m)`이 정리 1.5 (가)를 어느 행렬에 쓴 것인지 적고, Lean에서는 `transpose_three`를 증명한다.

```
cp -n exercises/01/C01-GOAL.lean MyC01Goal.lean
python3 check_exercise.py C01-GOAL MyC01Goal.lean
```

힌트: `transpose_twice`는 모든 행렬에 쓸 수 있다. 어떤 행렬에 쓰면 목표의 왼쪽 변이 나오는가?

[풀이 ↓](chapter-01/index.html#sol-C01-GOAL)

## C01-COORD · 좌표 하나 읽기 ★★
%%%
tag := "C01-COORD"
%%%

§1.5 증명의 단계 2를 Lean으로 쓴다. 두 번 전치한 행렬의 좌표 `(i, j)`는 원래 행렬의 같은 좌표다. 정리 `coordinate`를 증명하고, `rfl`로 닫히는 이유를 `transpose`의 정의로 설명한다.

```
cp -n exercises/01/C01-COORD.lean MyC01Coord.lean
python3 check_exercise.py C01-COORD MyC01Coord.lean
```

힌트: 목표에서 `i : Fin m.rows`, `j : Fin m.cols`다. 바깥 `transpose`를 한 번 펼치면 왼쪽 변이 `(transpose m).entry j i`가 된다. 안쪽 `transpose`를 펼치면 무엇이 되는가?

[풀이 ↓](chapter-01/index.html#sol-C01-COORD)

## C01-VALUE · 식 안의 세 번 전치 ★★
%%%
tag := "C01-VALUE"
%%%

정리 1.5 (나)를 한 번 써서 식의 진술을 얻는다. [C01-GOAL](chapter-01/index.html#C01-GOAL)의 식 버전이다. 종이에서는 $`v_ρ(T(T(T(e))))=v_ρ(T(e))`가 정리 1.5 (나)를 어느 식에 쓴 것인지 적고, Lean에서는 `value_three`를 증명한다.

```
cp -n exercises/01/C01-VALUE.lean MyC01Value.lean
python3 check_exercise.py C01-VALUE MyC01Value.lean
```

힌트: `value_trans_trans`의 왼쪽 변 `value ρ (.trans (.trans e))`가 목표의 왼쪽 변과 같아지려면 `e` 자리에 어떤 식이 와야 하는가?

[풀이 ↓](chapter-01/index.html#sol-C01-VALUE)

# 과제
%%%
tag := "ch01-homework"
number := false
%%%

과제는 언어를 넓힌다. 식에 정수 배율을 가진 스칼라곱 $`a·e`를 더한다. $`a·e`의 값은 모양을 그대로 두고 모든 원소에 정수 $`a`를 곱한 행렬이다. 이 과제에서 스칼라곱 줄기가 시작된다. 2·3장은 $`a·e`의 오류 규칙을, 5장은 순회를 더한다. 6장에서는 명령을 정의하고 7장에서는 그 명령으로 식을 번역한다. 8장은 모양 규칙을 더하고, 9장은 배율 명령의 작은걸음 규칙을 다루며, [10장](chapter-10/index.html#C10-SCALE)이 앞으로 시뮬레이션으로 줄기를 마무리한다.

행렬의 스칼라곱은 `scaleMatrix`다. 뒤 장의 과제도 이 정의를 그대로 쓴다.

```lean
def scaleMatrix (a : Int) (m : Matrix) : Matrix :=
  ⟨m.rows, m.cols, fun i j => a * m.entry i j⟩
```

확장 언어 `SExpr`와 그 값 `svalue`는 과제의 Lean 파일마다 따로 정의한다. 장 파일의 선언과 이름이 겹치지 않도록 각 파일은 자기 이름공간(`C01Scale` 등)을 쓴다. 2장은 덧셈까지 갖춘 자기 `SExpr`를 정의한다. 뒤 장은 [C01-SWAP](chapter-01/index.html#C01-SWAP)의 둘째 정리를 `transpose_scale`이라는 이름으로 쓰며, 이 정리는 그 문제의 풀이 뒤에 적어 둔다.

## C01-SCALE · 값의 등식 하나 ★
%%%
tag := "C01-SCALE"
%%%

시작 파일의 `svalue`는 `value`와 같은 세 줄에 넷째 줄 `.scale`을 더한 것이다. 종이에서는 정의 1.4의 형식으로 $`v_ρ(a·e)=…`를 쓴다. Lean에서는 `sorry`로 비운 넷째 줄을 쓴다.

```
cp -n exercises/01/C01-SCALE.lean MyC01Scale.lean
python3 check_exercise.py C01-SCALE MyC01Scale.lean
```

힌트: $`a·e`의 값은 자식 $`e`의 값 하나로 정해진다. 셋째 줄 `.trans`와 같은 꼴로 쓰고 `scaleMatrix`를 쓴다.

[풀이 ↓](chapter-01/index.html#sol-C01-SCALE)

## C01-SWAP · 좌표 하나로 하는 증명 ★★
%%%
tag := "C01-SWAP"
%%%

$`a`배 한 행렬을 전치한 것과 전치한 행렬을 $`a`배 한 것은 같다. 종이에서는 모양이 $`r×c`인 $`m`과 좌표 $`(i,j)`($`0≤i<c`, $`0≤j<r`)를 잡고, $`τ(a·m)`과 $`a·τ(m)`의 모양과 $`(i,j)`의 원소를 각각 계산한다. Lean에서는 같은 계산이 어느 정의를 펼치면 되는지 찾아 모양 보존 `scale_shape`와 `transpose_scale`을 `rfl`로 닫는다.

```
cp -n exercises/01/C01-SWAP.lean MyC01Swap.lean
python3 check_exercise.py C01-SWAP MyC01Swap.lean
```

힌트: `transpose`와 `scaleMatrix`를 한 번씩 펼치면 두 쪽은 각각 어떤 익명 생성자 값이 되는가?

[풀이 ↓](chapter-01/index.html#sol-C01-SWAP)

## C01-ORDER · `T(a·e)`와 `a·T(e)` ★★
%%%
tag := "C01-ORDER"
%%%

모든 환경에서 두 식 $`T(a·e)`와 $`a·T(e)`의 값이 같음을 보인다. 종이에서는 $`m=v_ρ(e)`를 잡고 [C01-SWAP](chapter-01/index.html#C01-SWAP)의 등식 $`τ(a·m)=a·τ(m)`을 쓴다. Lean에서는 `value_trans_scale`을 증명한다. C01-SWAP 문항의 정리는 `transpose_scale`이라는 이름으로 쓸 수 있다.

```
cp -n exercises/01/C01-ORDER.lean MyC01Order.lean
python3 check_exercise.py C01-ORDER MyC01Order.lean
```

힌트: 정리 1.5 (나)의 증명처럼 $`e`로 경우를 나눌 필요는 없다. 양쪽에서 `svalue`를 한 겹씩 펼치면 어떤 행렬 등식이 남는가?

[풀이 ↓](chapter-01/index.html#sol-C01-ORDER)

## C01-HAND · Lean으로 확인하는 손계산 ★
%%%
tag := "C01-HAND"
%%%

$`2·A`를 종이로 계산한다. $`A`의 모든 원소를 두 배 한 행렬의 모양과 행을 `hw4a`에 적는다. 그다음 그 행렬을 전치한 $`τ(2·A)`의 모양과 행을 `hw4b`에 적는다. 형식은 `view`의 출력과 같다([C01-CALC](chapter-01/index.html#C01-CALC) 참고). Lean은 `rfl`로 계산이 맞는지 확인한다.

```
cp -n exercises/01/C01-HAND.lean MyC01Hand.lean
python3 check_exercise.py C01-HAND MyC01Hand.lean
```

힌트: $`A`의 행은 \[−2, −1, 0\], \[1, 2, 3\]이다. 두 배 한 뒤의 전치는 $`2·τ(A)`와 같고, $`τ(A)`의 행은 §1.2에서 읽었다.

[풀이 ↓](chapter-01/index.html#sol-C01-HAND)

## C01-ZERO · `0·e`는 상수가 아니다 ★
%%%
tag := "C01-ZERO"
%%%

$`0·e`는 영행렬이지만 모양은 $`e`의 값을 따른다. $`0·x`를 모양이 $`1×1`인 영 리터럴 `zeroLit`으로 바꾸는 변환을 모든 환경에서 쓸 수는 없음을 보인다. 환경 $`ρ_A`에서 두 식의 값의 모양을 종이에서 먼저 구해 `hw5a`와 `hw5b`에 적고, `rfl`로 확인한다. `shape`는 모양(행의 수, 열의 수)을 돌려준다.

종이에서는 모양이 다른 두 값은 같은 행렬이 아니라는 데서 출발해, $`ρ_A`에서 $`0·x`와 `zeroLit`이 다른 결과를 내므로 이 변환을 모든 환경에서 쓸 수 없다고 논증한다. $`x`가 $`1×1` 행렬인 환경에서는 두 결과가 같을 수도 있다. 올바른 변환은 모든 환경에서 같은 값을 내야 하므로, 한 환경의 불일치로 충분하다.

```
cp -n exercises/01/C01-ZERO.lean MyC01Zero.lean
python3 check_exercise.py C01-ZERO MyC01Zero.lean
```

힌트: $`ρ_A`에서 $`x`의 값은 무엇이고 모양은 무엇인가? 리터럴의 값은 환경에 따라 달라지는가?

[풀이 ↓](chapter-01/index.html#sol-C01-ZERO)

# 풀이
%%%
tag := "ch01-solutions"
number := false
%%%

## C01-CALC
%%%
tag := "sol-C01-CALC"
%%%

$`D`는 $`3×1`이고 행은 \[2\], \[1\], \[0\]이다. 전치는 $`1×3`이고 $`τ(D)[0,j]=D[j,0]`이므로 행 하나 \[2, 1, 0\]을 가진다. `rfl`은 양변이 같은 값으로 계산된다는 것만 확인한다.

```lean -keep
def ex1 : (Nat × Nat) × List (List Int) := ((1, 3), [[2, 1, 0]])

theorem ex1_check : view (transpose D) = ex1 := rfl
```

## C01-PROBE
%%%
tag := "sol-C01-PROBE"
%%%

첫째 입력은 $`1×1` 행렬이다. $`1×1` 행렬은 대칭이어서 전치해도 그대로이므로 가짜 변환이 들키지 않는다. 두 값 모두 `((1, 1), [[5]])`다.

둘째 입력은 $`1×2` 행렬 \[0, 1\]이다. 전치하면 $`2×1` 행렬 \[0\], \[1\]이 되므로 `once`의 모양은 (2, 1), `twice`의 모양은 (1, 2)로 다르다.

셋째 입력은 $`m_3[0,1]=1`, $`m_3[1,0]=3`인 정사각 행렬이다. 좌표 (0, 1)에서 `once m₃`는 $`τ(m_3)[0,1]=m_3[1,0]=3`, `twice m₃`는 $`m_3[0,1]=1`이다. 모양은 둘 다 (2, 2)다. `rfl`은 쌍의 두 성분이 `p₁`, `p₂`, `p₃`에 적은 값으로 계산되는지 확인한다.

```lean -keep
def m₁ : Matrix := ⟨1, 1, fun _ _ => 5⟩
def m₂ : Matrix := ⟨1, 2, fun _ j => Int.ofNat j.val⟩
def m₃ : Matrix := ⟨2, 2, fun i j => Int.ofNat (3 * i.val + j.val)⟩

def p₁ : ((Nat × Nat) × List (List Int)) × ((Nat × Nat) × List (List Int)) :=
  (((1, 1), [[5]]), ((1, 1), [[5]]))
def p₂ : ((Nat × Nat) × List (List Int)) × ((Nat × Nat) × List (List Int)) :=
  (((2, 1), [[0], [1]]), ((1, 2), [[0, 1]]))
def p₃ : ((Nat × Nat) × List (List Int)) × ((Nat × Nat) × List (List Int)) :=
  (((2, 2), [[0, 3], [1, 4]]), ((2, 2), [[0, 1], [3, 4]]))

theorem probe₁ : (once m₁, twice m₁) = p₁ := rfl

theorem probe₂ : (once m₂, twice m₂) = p₂ := rfl

theorem probe₃ : (once m₃, twice m₃) = p₃ := rfl
```

## C01-GOAL
%%%
tag := "sol-C01-GOAL"
%%%

`transpose_twice`를 행렬 `transpose m`에 쓰면 곧바로 `transpose (transpose (transpose m)) = transpose m`이 나온다. 왼쪽의 앞 두 전치가 `transpose_twice`의 왼쪽 변이고, 마지막 하나는 인자 `transpose m`의 일부다. 종이에서는 정리 1.5 (가)를 $`m` 대신 $`τ(m)`에 쓴 것이다.

```lean -keep
theorem transpose_three (m : Matrix) :
    transpose (transpose (transpose m)) = transpose m := transpose_twice (transpose m)
```

## C01-COORD
%%%
tag := "sol-C01-COORD"
%%%

`(transpose (transpose m)).entry i j`는 `(transpose m).entry j i`로, 다시 `m.entry i j`로 계산된다. `transpose`의 정의가 새 `entry`를 `fun i j => m.entry j i`로 주므로, 두 번 쓰면 원래 좌표로 돌아온다.

```lean -keep
theorem coordinate (m : Matrix) (i : Fin m.rows) (j : Fin m.cols) :
    (transpose (transpose m)).entry i j = m.entry i j := rfl
```

## C01-VALUE
%%%
tag := "sol-C01-VALUE"
%%%

`value_trans_trans`를 식 `.trans e`에 쓴다. 왼쪽 변은 `value ρ (.trans (.trans (.trans e)))`, 오른쪽 변은 `value ρ (.trans e)`다. 종이에서는 정리 1.5 (나)를 $`e` 대신 $`T(e)`에 쓴 것이다.

```lean -keep
theorem value_three (ρ : Env) (e : Expr) :
    value ρ (.trans (.trans (.trans e))) = value ρ (.trans e) :=
  value_trans_trans ρ (.trans e)
```

## C01-SCALE
%%%
tag := "sol-C01-SCALE"
%%%

종이의 등식은 $`v_ρ(a·e)=a·v_ρ(e)`이다. $`a·e`의 값은 자식 $`e`의 값 하나로 정해지므로 그 줄은 전치의 줄과 같은 꼴이다. Lean에서 $`a·v_ρ(e)`는 `scaleMatrix a (svalue ρ e)`다. 이 줄도 자식에서 재귀 호출을 한 번 하므로 정의는 여전히 구조적 재귀다.

```lean -keep
namespace C01Scale

inductive SExpr where
  | lit (matrix : Matrix)
  | var (name : String)
  | trans (child : SExpr)
  | scale (a : Int) (child : SExpr)

def svalue (ρ : Env) : SExpr → Matrix
  | .lit m => m
  | .var x => ρ x
  | .trans e => transpose (svalue ρ e)
  | .scale a e => scaleMatrix a (svalue ρ e)

end C01Scale
```

## C01-SWAP
%%%
tag := "sol-C01-SWAP"
%%%

왼쪽 $`τ(a·m)`은 $`a·m`이 $`r×c`이고 전치가 축을 맞바꾸므로 모양이 $`c×r`이다. 오른쪽 $`a·τ(m)`도 $`τ(m)`이 $`c×r`이고 $`a`배는 모양을 바꾸지 않으므로 $`c×r`이다. 좌표 $`(i,j)`에서 왼쪽 원소는 $`(a·m)[j,i]=a·m[j,i]`, 오른쪽 원소는 $`a·τ(m)[i,j]=a·m[j,i]`이다. 두 원소가 같다.

Lean에서는 `transpose`와 `scaleMatrix`를 펼치면 두 쪽이 모두 `⟨m.cols, m.rows, fun i j => a * m.entry j i⟩`가 되므로 `rfl`이 닫는다. 모양 보존 `scale_shape`도 `scaleMatrix`의 두 축 필드가 `m`의 것이어서 `rfl`이다.

```lean -keep
namespace C01Swap

theorem scale_shape (a : Int) (m : Matrix) : shape (scaleMatrix a m) = shape m := rfl

theorem transpose_scale (a : Int) (m : Matrix) :
    transpose (scaleMatrix a m) = scaleMatrix a (transpose m) := rfl

end C01Swap
```

장 파일은 둘째 정리를 문제의 이름공간 밖에서 한 번 더 진술하고, 뒤 장은 이것을 `Chapter01.transpose_scale`로 쓴다.

```lean
theorem transpose_scale (a : Int) (m : Matrix) :
    transpose (scaleMatrix a m) = scaleMatrix a (transpose m) := rfl
```

## C01-ORDER
%%%
tag := "sol-C01-ORDER"
%%%

정의를 펼치면 `svalue ρ (.trans (.scale a e))`는 `transpose (scaleMatrix a (svalue ρ e))`이고, `svalue ρ (.scale a (.trans e))`는 `scaleMatrix a (transpose (svalue ρ e))`이다. 이 등식이 정확히 `transpose_scale`을 행렬 `svalue ρ e`에 쓴 결론이다. 종이에서 $`m=v_ρ(e)`를 잡고 $`τ(a·m)=a·τ(m)`을 쓰는 것과 같다. 정리 1.5 (나)와 같은 이유로 $`e`로 경우를 나눌 필요는 없다.

```lean -keep
namespace C01Order

inductive SExpr where
  | lit (matrix : Matrix)
  | var (name : String)
  | trans (child : SExpr)
  | scale (a : Int) (child : SExpr)

def svalue (ρ : Env) : SExpr → Matrix
  | .lit m => m
  | .var x => ρ x
  | .trans e => transpose (svalue ρ e)
  | .scale a e => scaleMatrix a (svalue ρ e)

theorem value_trans_scale (ρ : Env) (a : Int) (e : SExpr) :
    svalue ρ (.trans (.scale a e)) = svalue ρ (.scale a (.trans e)) :=
  transpose_scale a (svalue ρ e)

end C01Order
```

## C01-HAND
%%%
tag := "sol-C01-HAND"
%%%

$`A`의 행 \[−2, −1, 0\], \[1, 2, 3\]을 두 배 하면 \[−4, −2, 0\], \[2, 4, 6\]이다. 모양은 $`2×3`이다. 전치는 $`3×2`이고 $`τ(2·A)[i,j]=(2·A)[j,i]`이므로 행이 \[−4, 2\], \[−2, 4\], \[0, 6\]이다. [C01-SWAP](chapter-01/index.html#C01-SWAP)에 따라 이것은 $`2·τ(A)`와 같고, $`τ(A)`의 행은 \[−2, 1\], \[−1, 2\], \[0, 3\]이다.

```lean -keep
def hw4a : (Nat × Nat) × List (List Int) := ((2, 3), [[-4, -2, 0], [2, 4, 6]])
def hw4b : (Nat × Nat) × List (List Int) := ((3, 2), [[-4, 2], [-2, 4], [0, 6]])

theorem two_times_A : view (scaleMatrix 2 A) = hw4a := rfl

theorem transpose_two_times_A : view (transpose (scaleMatrix 2 A)) = hw4b := rfl
```

## C01-ZERO
%%%
tag := "sol-C01-ZERO"
%%%

$`ρ_A`에서 $`x`의 값은 $`2×3`인 $`A`다. $`0·x`는 모양을 유지하고 모든 원소에 0을 곱하므로 모양 (2, 3)인 영행렬이다. `zeroLit`의 값은 리터럴 그대로이고 모양은 (1, 1)이다. 모양 (2, 3)과 (1, 1)이 다르므로 두 값은 다르다. 모든 원소가 0인 두 영행렬도 모양이 다르면 다른 행렬이라는 §1.1의 말을 여기서 쓴다.

```lean -keep
namespace C01Zero

inductive SExpr where
  | lit (matrix : Matrix)
  | var (name : String)
  | trans (child : SExpr)
  | scale (a : Int) (child : SExpr)

def svalue (ρ : Env) : SExpr → Matrix
  | .lit m => m
  | .var x => ρ x
  | .trans e => transpose (svalue ρ e)
  | .scale a e => scaleMatrix a (svalue ρ e)

def zeroLit : SExpr := .lit ⟨1, 1, fun _ _ => 0⟩

def hw5a : Nat × Nat := (2, 3)
def hw5b : Nat × Nat := (1, 1)

theorem zero_shape : shape (svalue ρA (.scale 0 (.var "x"))) = hw5a := rfl

theorem lit_shape : shape (svalue ρA zeroLit) = hw5b := rfl

end C01Zero
```

```lean -show
end Chapter01
```
