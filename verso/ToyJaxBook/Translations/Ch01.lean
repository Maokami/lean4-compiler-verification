-- English SHA-256: 19e83ac39e174f92c92f0e45c2da79057f09a9991b27b26972eedd5e0336cac7
-- Terminology SHA-256: 9a8cb765be343c346fd1744841415084922bafe631d803c3fd13a07866c68a6a
import VersoManual
import ToyJaxBook.Disclosure

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "행렬 식과 값" =>
%%%
tag := "ch01"
file := "chapter-01"
%%%

:::chapterGuide
*이 장에서.* 행렬·모양·전치와 리터럴·변수·전치 식을 위한 가장 단순한 인터프리터를 정의하고, 모든 입력에 대해 두 번의 전치가 상쇄됨을 증명한다.

*선수 지식.* 정수 인덱스와 함수에 대한 기초 이해만으로 충분하며 Lean 4 사전 경험은 필요하지 않다.

*이어지는 내용.* 2장은 행렬 덧셈과 모양 불일치 오류, 귀납적 평가 규칙을 더한다.
:::

*Lean 4* · [ToyJaxBook.Core.Ch01](lean/Ch01.html) (값과 전치) · [전체 Lean 소스](lean/index.html)

컴파일러가 식 $`T(T(x))`를 받았다고 하자. $`T`는 전치하라는 뜻이고 $`x`는 아직 값이 정해지지 않은 입력의 이름이다. 입력이 두 행 $`[−2, −1, 0]`, $`[1, 2, 3]`으로 이루어진 행렬 $`A`라면 전치는 세 행 $`[−2, 1]`, $`[−1, 2]`, $`[0, 3]`을 만들고, 한 번 더 전치하면 $`A`로 돌아온다. 그렇다면 컴파일러는 입력을 보기 전에 $`T` 두 개를 지워도 될까? 하나만 지우면 어떨까? 입력 하나에서 맞았다는 확인은 다른 입력에 대한 증명이 아니고, 입력 몇 개로 시험하다가는 틀린 변환이 우연히 통과하기도 한다. 이 질문에 답하려면 먼저 ‘식’과 ‘식이 내는 값’을 따로 세워야 한다.

이 책은 행렬을 계산하는 식을 고쳐 쓰고 스택 명령으로 옮겨도 같은 값이 나온다는 것을 증명하는 책이다. 1장은 그 가장 작은 조각을 만든다. 식은 리터럴, 이름, 전치 세 가지뿐이고, 값을 내는 함수 하나가 그 식들을 읽는다. 이 함수는 식과 입력을 받아 값을 돌려주는 가장 단순한 인터프리터다. 2장은 덧셈을 더해 이 함수가 값을 못 낼 수도 있게 만들고, 5장은 이 인터프리터 위에서 식을 고쳐 쓰는 최적화기를 세운다. 이 장을 덮을 때 독자는 두 가지를 할 수 있어야 한다. 식과 그 식의 값을 구별해 말하고, 모든 입력에 대해 전치 두 번을 지울 수 있는 이유를 좌표 하나를 따라가며 설명한다.

*시작하기 전에 Lean 실행하기.* 본문의 정의, 예, 기대 출력은 `pilot/Chapter01/Core.lean`에도 있다. 지금 이 파일을 한 번 실행해 두면 뒤에서 헤매지 않는다. 연습 문제에는 따로 시작 파일이 있으며 「연습」 절에서 설명한다. Lean은 [공식 설치 안내](https://lean-lang.org/install/)를 따라 설치한다. VS Code에서는 Lean 4 확장을 쓰고, 터미널만 쓴다면 버전 관리자 `elan`을 쓴다. 연습의 검사기를 돌리려면 Python 3도 필요하다. [실습 파일](practice/index.html) 페이지에서 practice.zip을 내려받아 빈 폴더에 풀거나, 교재 저장소의 체크아웃을 쓴다. 어느 쪽이든 Lean 프로젝트는 `pilot/`에 있다. 아래 명령은 그 폴더로 들어가 장 모듈을 한 번 빌드하고 이 장의 파일을 실행한다.

```
cd pilot
lake build
lake env lean Chapter01/Core.lean
```

출력은 이 장이 §1.6부터 보이는 기대 출력을 차례대로 되풀이한다. 첫 줄은 `((2, 3), [[0, 0, 0], [1, 2, 3]])`이다.

```lean -show
namespace Chapter01
```

# 행렬과 모양
%%%
tag := "ch01-s1"
%%%

행렬 $`m`은 행의 수 $`r`, 열의 수 $`c`, 그리고 $`0≤i<r`, $`0≤j<c`인 모든 좌표에서 읽는 정수 $`m[i,j]`로 이루어진다. 번호는 0부터 센다. $`m[1,0]`은 둘째 행의 첫째 원소다. $`r`과 $`c`를 묶어 모양이라 하고 $`r×c`로 쓴다. 두 행렬이 같다는 말은 모양이 같고 모든 좌표의 원소가 같다는 뜻이다. 원소가 같아 보여도 모양이 다르면 다른 행렬이다. 이 책의 원소는 정수이며, 소수나 분수는 나오지 않는다.

이 책이 끝까지 쓰는 행렬은 둘이다. $`A`는 두 행 세 열이고, $`D`는 세 행 한 열이다. 둘 다 원소를 규칙으로 정할 수 있다.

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

규칙으로 표의 행을 다시 만들어 보자. $`A[0,0]=3·0+0−2=−2`이고 $`A[1,2]=3·1+2−2=3`이다. 첫째 행의 세 원소는 $`j=0,1,2`에서 $`−2,−1,0`이고 둘째 행은 $`1,2,3`이다. $`D`는 열이 하나뿐이어서 $`D[0,0]=2`, $`D[1,0]=1`, $`D[2,0]=0`이다. 모양은 원소와 별개의 정보다. 이 구별은 §1.5 끝의 경계 사례에서 원소가 하나도 없는 행렬을 볼 때 다시 필요해진다.

# 전치를 손으로 따라가기
%%%
tag := "ch01-s2"
%%%

전치는 행과 열을 맞바꾼 행렬이다. $`m`이 $`r×c`이면 전치 $`τ(m)`은 $`c×r`이고, 좌표 $`(i,j)`의 원소로 $`m[j,i]`를 갖는다. $`τ(A)`를 좌표마다 읽어 보자. $`A`가 $`2×3`이므로 $`τ(A)`는 $`3×2`이고 좌표는 $`0≤i<3`, $`0≤j<2`이다. 각 좌표는 $`A`에서 맞바꾼 자리를 읽는다.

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

그래서 $`τ(A)`의 행은 \[−2, 1\], \[−1, 2\], \[0, 3\]이다. 한 번 더 전치하면 모양이 $`2×3`으로 돌아오고, 좌표 $`(i,j)`는 $`τ(A)`의 $`(j,i)`를 읽는다. $`τ(τ(A))[0,1]`은 $`τ(A)[1,0]=−1`이고 $`τ(τ(A))[1,0]`은 $`τ(A)[0,1]=1`이다. 여섯 좌표를 모두 읽으면 행 \[−2, −1, 0\], \[1, 2, 3\]이 나오며, 이것이 $`A`다. 원소 하나만 따라가도 같은 일이 보인다. $`A`에서 둘째 행 첫째 열에 있던 1은 $`τ(A)`에서 첫째 행 둘째 열로 가고, 두 번째 전치에서 원래 자리로 돌아온다. 좌표로 쓰면 $`(1,0)→(0,1)→(1,0)`이다. $`D`로도 해 보자. $`τ(D)`는 $`1×3`이고 $`τ(D)[0,j]=D[j,0]`이므로 행은 \[2, 1, 0\]이다. 한 번 더 전치하면 $`3×1` 열로 돌아와 $`D`다.

이제 전치를 한 번만 지우는 변환을 시험하자. $`T(T(x))`를 $`T(x)`로 바꾸는 ‘가짜 최적화’가 있다고 하자. 변환이 올바르다면 두 식이 모든 입력에서 같은 값을 내야 한다. $`T(T(x))`는 입력을 두 번 전치하라는 식이고(식과 값은 §1.3과 §1.4에서 정의한다), 그 값은 입력 $`m` 자신이다. $`T(x)`의 값은 $`τ(m)`이므로, 시험은 입력마다 $`m`과 $`τ(m)`을 비교하는 일이다. 입력 셋을 골랐다. $`A` 말고 $`2×2` 행렬 둘이 더 있다. $`P[i,j]=i+j`이므로 $`P`의 행은 \[0, 1\], \[1, 2\]이고, $`Q[i,j]=2i+j`이므로 $`Q`의 행은 \[0, 1\], \[2, 3\]이다.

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

$`P`만으로 시험했다면 가짜 변환을 올바르다고 믿었을 것이다. $`P[i,j]=P[j,i]`여서 전치해도 그대로이기 때문이다. $`A`는 모양으로, $`Q`는 같은 모양 안의 원소로 변환이 거짓임을 드러낸다. 정사각이 아닌 행렬은 모양만 봐도 가짜가 들통나고, 정사각이면서 대칭이 아닌 행렬은 원소까지 봐야 한다. 반례 하나는 변환이 틀렸음을 보여 주지만, 입력 몇 개가 통과했다는 사실은 변환이 옳다는 증거가 되지 못한다. 모든 입력에 대한 증명이 필요하다. 입력이 무엇인지 모르는 채 증명하려면 입력이 들어갈 자리를 이름으로 적어 둔 식이 있어야 한다.

# 식과 환경
%%%
tag := "ch01-s3"
%%%

컴파일러는 계산 결과가 아니라 계산을 적은 글을 받는다. 두 전치가 연속해 있는지 알려면 식의 모양을 읽을 수 있어야 하므로, 식은 값이 아니라 _데이터_로 적는다. 이 장의 식은 세 가지다. 리터럴 $`⟨m⟩`은 행렬 $`m` 자체를 담고, 변수 $`x`는 이름이며, 전치 $`T(e)`는 식 $`e`를 전치하라는 뜻이다. $`T(T(x))`를 나무로 그리면 다음과 같다.

```
T
└─ T
   └─ x
```

식을 값이 아닌 나무로 적는 방식은 자매 교재 「프로그래밍 언어」(PL) 1장이 산술식 $`x+4`를 다루는 방식과 같다. 식은 유한한 나무이고, 값은 나무를 읽어 낸 결과다. 나무를 가지고 있어야 4장에서 나무를 고쳐 쓸 수 있다. 값만 가지고 있으면 $`T(T(x))`와 $`x`가 같은 값을 내는지는 계산할 수 있어도, 식에 전치가 두 개 있다는 사실은 볼 수 없다. 식과 값이 다른 것임은 이런 데서도 보인다. 리터럴 $`⟨A⟩`와 변수 $`x`는 $`x`에 $`A`를 주는 환경에서 같은 값 $`A`를 내지만 다른 나무이고, $`x`에 $`D`를 주는 환경에서는 값마저 달라진다.

이름 $`x`가 어떤 행렬인지는 식에 적혀 있지 않다. 이름에 행렬을 주는 것이 환경이다.

*정의 1.1 (식과 환경).* 식은 $`e ::= ⟨m⟩ \mid x \mid T(e)`로 만든 유한한 나무다. 여기서 $`m`은 행렬, $`x`는 이름이다. 환경 $`ρ`는 모든 이름에 행렬 하나를 주는 함수다. 이름 자체에는 모양이 정해져 있지 않고, 환경이 정해 주는 순간 모양이 정해진다.

이 장의 식 전체를 $`L_1`이라 쓴다. 2장은 여기에 덧셈을 더한 더 큰 언어를 쓰고, 이 장의 식은 그 언어 안에 같은 나무로 들어간다. 이 책이 쓰는 환경은 둘이다. $`ρ_A`는 이름 $`x`에 $`A`를 주고 다른 모든 이름에는 $`D`를 준다. $`ρ_D`는 모든 이름에 $`D`를 준다. 이 장의 주 예제는 $`x`만 쓰지만, 4장이 다른 이름 $`y`를 쓰므로 같은 환경을 처음부터 이렇게 정해 둔다. 다음 표는 몇 개의 식을 나무의 모양과 괄호 표기로 나란히 놓은 것이다.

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
tag := "ch01-s4"
%%%

식의 값은 나무의 잎에서 뿌리로 올라오며 계산한다. 리터럴의 값은 그 행렬이고, 변수의 값은 환경이 준 행렬이며, 전치의 값은 자식의 값을 전치한 것이다. 이 세 줄이 정의의 전부다.

*정의 1.2 (전치와 식의 값).* 행렬 $`m`의 전치 $`τ(m)`은 $`m`이 $`r×c`일 때 모양이 $`c×r`이고 $`τ(m)[i,j]=m[j,i]`인 행렬이다. 환경 $`ρ` 아래에서 식 $`e`의 값 $`v_ρ(e)`는 다음 세 등식으로 정한다.

$$`v_ρ(⟨m⟩)=m,\qquad v_ρ(x)=ρ(x),\qquad v_ρ(T(e))=τ(v_ρ(e))`

셋째 등식은 이렇게 읽는다. “$`T(e)`의 값은, 먼저 $`e`의 값을 구하고 그 행렬을 전치한 것이다.” $`T(T(x))`의 값을 $`ρ_A`에서 등식으로 따라가 보자. 바깥 $`T`는 안쪽 $`T(x)`의 값을 요구하고, 안쪽 $`T`는 $`x`의 값을 요구하므로, 계산은 $`x`에서 시작해 한 겹씩 올라온다.

$$`v_ρ(T(T(x)))=τ(v_ρ(T(x)))=τ(τ(v_ρ(x)))=τ(τ(ρ_A(x)))=τ(τ(A))=A`

같은 계산을 두 환경에서 부분식마다 모으면 아래 표가 된다.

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

같은 정의로 다른 식도 읽을 수 있다. $`ρ_A`에서 이름 $`y`의 값은 $`ρ_A(y)=D`이고, 리터럴 $`⟨D⟩`의 값은 환경과 무관하게 $`D`다. 식 $`T(⟨D⟩)`의 값은 어느 환경에서나 $`τ(D)`다.

이 정의에는 의도적인 단순화가 하나 있다. 모든 식이 값을 낸다는 것이다. 세 종류의 식은 어떤 환경에서도 행렬을 만든다. 행렬 값을 내지 못하고 모양 오류로 끝나는 식은 §1.7에서 만나는 덧셈이 만든다. 그런 식에서는 $`v_ρ(e)`라는 행렬이 없으므로 이 정의가 서지 않으며, 이 단순화는 2장에서 바로잡는다.

정의에서 눈여겨볼 점이 하나 더 있다. $`v_ρ(T(e))`는 $`e`의 값 $`v_ρ(e)`로만 정해지고 $`e`가 어떤 모양의 나무인지는 쓰지 않는다. $`e`가 변수이든 전치가 열 겹 쌓인 식이든 값은 행렬 하나다. 다음 절의 증명이 이 점을 쓴다.

# 두 번 전치의 증명
%%%
tag := "ch01-s5"
%%%

$`T(T(x))`를 $`x`로 바꿔도 되는지를 모든 환경에서 묻는 말이 정리 1.3이다. 식에 대한 진술 (나)는 행렬에 대한 진술 (가)에서 나온다. (가)는 4장이 ‘행렬 법칙’이라 부르며 인용한다.

*정리 1.3 (두 번 전치).* (가) 모든 행렬 $`m`에 대해 $`τ(τ(m))=m`이다. (나) 모든 환경 $`ρ`와 모든 식 $`e∈L_1`에 대해 $`v_ρ(T(T(e)))=v_ρ(e)`이다.

(가)의 증명은 두 단계다. 두 행렬이 같으려면 모양이 같고 모든 좌표의 원소가 같아야 하므로, 모양과 원소를 따로 증명한다.

_증명 (가), 단계 1: 축의 복원._ $`m`이 $`r×c`라 하자. $`τ(m)`은 $`c×r`이고, $`τ(τ(m))`은 $`τ(m)`의 행의 수와 열의 수를 맞바꾼 $`r×c`이다. 맞바꿈을 두 번 하면 행의 수와 열의 수가 제자리로 돌아온다. 그러므로 $`τ(τ(m))`과 $`m`의 모양은 같다.

_증명 (가), 단계 2: 좌표의 복원._ $`0≤i<r`, $`0≤j<c`인 임의의 좌표 $`(i,j)`를 잡는다. $`τ(m)`은 $`c×r`이므로 좌표 $`(j,i)`가 유효하다($`j<c`, $`i<r`). $`τ`의 정의를 두 번 쓴다. $`τ(τ(m))[i,j]=τ(m)[j,i]=m[i,j]`이다. 첫째 등호는 $`τ(m)`을 대상으로 정의를 쓴 것이고, 둘째 등호는 $`m`을 대상으로 쓴 것이다. 좌표가 $`(i,j)→(j,i)→(i,j)`로 가서 돌아온다. 모양이 같고 모든 좌표의 원소가 같으므로 $`τ(τ(m))=m`이다. □

§1.2에서 $`A`로 읽은 여섯 좌표가 이 증명의 한 사례다. 증명은 $`A`의 원소를 하나도 쓰지 않았다. 쓴 것은 모양이 $`r×c`라는 사실과 $`τ`의 정의뿐이다. 그래서 같은 증명이 $`A`에도, $`D`에도, 원소가 백만 개인 행렬에도 읽힌다.

_증명 (나)._ 환경 $`ρ`와 식 $`e`를 임의로 잡고 $`m=v_ρ(e)`라 하자. $`e`가 얼마나 큰 나무든 $`m`은 행렬 하나다. 정의 1.2의 셋째 등식을 두 번 쓰면 $`v_ρ(T(T(e)))=τ(v_ρ(T(e)))=τ(τ(v_ρ(e)))=τ(τ(m))`이다. (가)가 $`τ(τ(m))=m`을 주고 $`m=v_ρ(e)`이므로 $`v_ρ(T(T(e)))=v_ρ(e)`이다. □

(나)의 증명은 $`e`의 모양에 대한 경우 나눔도, $`e`에 대한 귀납도 쓰지 않는다. 앞 절 끝에서 본 대로 $`T(e)`의 값은 $`e`의 값에만 달렸기 때문에, 증명은 $`e` 대신 그 값 $`m`에 대한 사실만 쓴다. 장 첫머리의 질문에 이제 답할 수 있다. 입력을 모르는 채 $`T(T(x))`를 $`x`로 바꿔도 된다. 식이 $`T(T(e))` 꼴이면 어디서나 $`e`로 바꿀 수 있고, 한 번 증명한 정리를 거듭 쓸 수도 있다. $`T(T(T(T(x))))`는 $`e=T(T(x))`에 정리를 써서 $`T(T(x))`와 같은 값을 내고, 같은 정리를 $`e=x`에 다시 써서 $`x`와 같은 값을 낸다. 전치가 세 겹이면 정리를 한 번만 쓸 수 있다. $`T(T(T(e)))`는 $`T(e)`에 정리를 쓴 것이어서 값이 $`v_ρ(T(e))`, 곧 $`τ(v_ρ(e))`다. 이 사실은 [C01-GOAL](chapter-01/index.html#C01-GOAL)과 [C01-VALUE](chapter-01/index.html#C01-VALUE)에서 행렬과 식에 대해 각각 증명한다.

같은 정리가 가짜 변환도 심판한다. $`T(T(x))`를 $`T(x)`로 바꾸는 변환이 모든 환경에서 옳다면, 정리 (나)에 따라 $`T(x)`의 값 $`τ(m)`이 $`m`과 같아야 한다. 그런데 $`τ(m)=m`이려면 모양 $`r×c`와 $`c×r`이 같아야 하므로 정사각이어야 하고, 정사각이어도 $`Q[0,1]=1`과 $`τ(Q)[0,1]=Q[1,0]=2`가 다르다. §1.2의 표가 보인 세 입력은 이 논증의 세 장면이다.

정의가 극단에서 어떻게 움직이는지 네 진술로 시험하자. 참인지 거짓인지 먼저 예측하고 읽자.

1. 모든 행렬 $`m`에 대해 $`τ(m)`과 $`m`의 모양이 같다.
1. 모든 정사각 행렬 $`m`에 대해 $`τ(m)=m`이다.
1. 원소가 하나도 없는 두 행렬 $`Z_{0×3}`과 $`Z_{3×0}`은 같다.
1. $`τ(τ(m))=m`은 원소가 하나도 없는 행렬에서도 성립한다.

첫째는 거짓이다. $`A`가 $`2×3`이고 $`τ(A)`가 $`3×2`다. 모양이 같아지는 것은 정사각일 때뿐이다. 둘째도 거짓이다. $`Q`는 정사각이지만 $`τ(Q)`의 행이 \[0, 2\], \[1, 3\]이어서 $`Q`와 다르다. $`τ(m)=m`인 행렬을 대칭 행렬이라 하며, $`P`가 그 예다. 셋째도 거짓이다. 두 행렬 모두 좌표가 없어서 읽을 원소가 없지만, 모양이 $`0×3`과 $`3×0`으로 다르다. 행의 목록으로 쓰면 차이가 눈에 보인다. $`Z_{0×3}`은 행이 없으니 빈 목록이고, $`Z_{3×0}`은 행이 세 개 있고 각 행이 비어 있다. 한편 $`Z_{0×3}`과 $`Z_{0×0}`은 둘 다 행 목록이 빈 목록이라 목록만 보면 구별되지 않지만, 모양이 $`0×3`과 $`0×0`이어서 다른 행렬이다. 모양은 원소와 별개의 정보라는 §1.1의 말이 여기서 쓰인다. 넷째는 참이다. 단계 2는 유효한 좌표가 없으면 확인할 것이 없고, 단계 1이 모양을 돌려준다. 구체적으로 $`τ(Z_{0×3})=Z_{3×0}`이고 $`τ(Z_{3×0})=Z_{0×3}`이다.

# Lean에서 행렬과 첫 증명
%%%
tag := "ch01-s6"
%%%

지금까지의 정의와 증명을 Lean으로 옮기자. 먼저 행렬이다. 행렬은 세 부분으로 이루어진 구조체 `Matrix`다. 행의 수 `rows`, 열의 수 `cols`, 그리고 좌표를 받아 정수를 돌려주는 함수 `entry`다.

```lean
structure Matrix where
  rows : Nat
  cols : Nat
  entry : Fin rows → Fin cols → Int
```

이 절의 코드는 `pilot/Chapter01/Core.lean`에 있다. `pilot/`에서 `lake env lean Chapter01/Core.lean`을 실행하고 출력을 아래 기대 출력과 비교한다.

`Fin n`은 0 이상 $`n` 미만인 자연수를 담는 타입이다. `entry`의 첫 좌표는 `Fin rows`, 둘째 좌표는 `Fin cols`여서, 범위를 벗어난 좌표는 타입이 거부한다. 정의 1.2에서 ‘유효한 좌표’라는 조건을 매번 쓰던 일을 타입이 맡는다. 행렬을 정수 목록의 목록으로 쓰지 않은 것은 행마다 길이가 다른 모순된 값을 만들 수 있기 때문이다. 두 축을 필드로 가진 구조체에서는 모양이 필드에서 바로 읽히고, 2장이 오류에 담을 모양도 이 필드다. 원소는 Lean의 `Int`다.

전치와 모양은 한 줄씩이다. `⟨a, b, c⟩`는 구조체의 필드를 차례로 적어 값을 만드는 익명 생성자이고, `fun i j => …`는 두 좌표를 받는 함수다. `transpose`는 축을 맞바꾸고, 새 `(i, j)`에서 원래 `(j, i)`를 읽는다. 정의 1.2의 첫 문장과 같다.

```lean
def transpose (m : Matrix) : Matrix :=
  ⟨m.cols, m.rows, fun i j => m.entry j i⟩
```

```lean
def shape (m : Matrix) : Nat × Nat := (m.rows, m.cols)
```

행렬을 화면에 보려면 행 목록으로 바꿔야 한다. `entry`가 함수이므로 Lean은 `Matrix`를 그대로 출력하지 못하고, `#eval sample`은 “could not synthesize a `Repr` or `ToString` instance”라는 오류를 낸다. `toRows`는 모든 행 번호와 열 번호를 차례로 읽어 정수의 목록의 목록을 만들고, `view`는 모양과 행 목록을 묶는다.

```lean
def toRows (m : Matrix) : List (List Int) :=
  (List.finRange m.rows).map fun i => (List.finRange m.cols).map (m.entry i)
```

```lean
def view (m : Matrix) : (Nat × Nat) × List (List Int) := (shape m, toRows m)
```

$`A`와 $`D`는 이 모듈의 `sample`과 `column`이다. `sample`은 `3 * i.val + j.val`에서 2를 뺀 값이다. `i.val`은 `Fin`의 번호를 자연수로 꺼내고, 뺄셈 전에 `Int.ofNat`으로 정수로 바꾼다.

```lean
def sample : Matrix :=
  ⟨2, 3, fun i j => Int.ofNat (3 * i.val + j.val) - 2⟩
```

```lean
def column : Matrix :=
  ⟨3, 1, fun i _ => 2 - Int.ofNat i.val⟩
```

순서를 바꾸면 값이 틀린다. 아래 `natSample`처럼 자연수에서 뺄셈을 먼저 하면 $`0−2`가 음수가 아니라 0이 되어 첫 행이 \[−2, −1, 0\]이 아니라 \[0, 0, 0\]으로 나온다. 오류 메시지도 없이 틀린 행렬이 만들어지므로, 새 행렬을 정의하면 `#eval view …`로 몇 개의 원소를 직접 읽어 본다.

```lean (name := natSub)
def natSample : Matrix := ⟨2, 3, fun i j => Int.ofNat (3 * i.val + j.val - 2)⟩

#eval view natSample
```

```leanOutput natSub
((2, 3), [[0, 0, 0], [1, 2, 3]])
```

이 둘에 이름 $`A`, $`D`를 붙인다. $`B`는 §1.7에서 쓴다.

```lean (name := matrices)
def A : Matrix := sample
def D : Matrix := column
```

이제 정리 1.3 (가)다. `theorem`은 이름 붙인 명제와 그 증명을 선언한다. 명제는 콜론 뒤에, 증명은 `:=` 뒤에 둔다. 먼저 좌표의 복원 중 한 단계인 $`τ(m)[i,j]=m[j,i]`다. 이 등식은 정의 그대로여서 `rfl`로 닫힌다. `rfl`은 양변이 정의를 펼치면 같은 항이라는 뜻이다.

```lean
theorem transpose_entry (m : Matrix) (i : Fin m.cols) (j : Fin m.rows) :
    (transpose m).entry i j = m.entry j i := by
  rfl
```

전체 (가)는 `transpose_twice`다. 증명은 두 줄이다. `cases m`은 구조체 `m`을 세 필드 `rows`, `cols`, `entry`로 풀어, 임의의 행렬이 있다는 가정을 구체적인 `⟨r, c, f⟩` 꼴로 바꾼다. 그러면 `transpose`를 두 번 적용한 결과의 세 필드가 각각 `r`, `c`, `f`로 계산되고 `rfl`이 닫는다.

```lean
theorem transpose_twice (m : Matrix) : transpose (transpose m) = m := by
  cases m
  rfl
```

종이의 두 단계가 이 두 줄에 모두 들어 있다. 단계 1의 축은 두 번 맞바꾼 `rows`가 `r`로 계산된다는 것이고, 단계 2의 좌표는 두 번 맞바꾼 `entry`가 `fun i j => f i j`로 계산된다는 것이다. 이 두 단계가 따로 보이도록 정리로 쓸 수도 있다. 축은 행의 수와 열의 수 각각 `rfl`이다. 좌표는 앞의 `transpose_entry`를 `transpose m`에 한 번, `m`에 한 번 쓴 두 등식을 `.trans`로 잇는다. `.trans`는 `a = b`와 `b = c`에서 `a = c`를 만든다.

```lean (name := twice_axes)
theorem transpose_twice_rows (m : Matrix) : (transpose (transpose m)).rows = m.rows := rfl

theorem transpose_twice_cols (m : Matrix) : (transpose (transpose m)).cols = m.cols := rfl
```

```lean (name := twice_entry)
theorem transpose_twice_entry (m : Matrix) (i : Fin m.rows) (j : Fin m.cols) :
    (transpose (transpose m)).entry i j = m.entry i j :=
  (transpose_entry (transpose m) i j).trans (transpose_entry m j i)
```

:::table +header
*
  * §1.5의 산문 증명
  * Lean 증명
*
  * 단계 1: $`τ(τ(m))`의 행의 수는 $`r`이다.
  * `transpose_twice_rows`, `rfl`
*
  * 단계 1: $`τ(τ(m))`의 열의 수는 $`c`이다.
  * `transpose_twice_cols`, `rfl`
*
  * 단계 2: $`τ(τ(m))[i,j]=τ(m)[j,i]`
  * `transpose_entry (transpose m) i j`
*
  * 단계 2: $`τ(m)[j,i]=m[i,j]`
  * `transpose_entry m j i`
*
  * 두 등식을 잇는다.
  * `.trans`
*
  * 모양과 모든 원소가 같으므로 행렬이 같다.
  * `transpose_twice`의 `cases m`과 `rfl`
:::

구조체는 세 필드의 묶음이다. 필드를 하나씩 확인해 모두 같으면 구조체도 같다. Lean은 구조체를 자기 필드로 다시 조립한 값을 원래 값과 같게 보므로 `cases m` 없이 `rfl`만으로도 같은 정리가 닫힌다. 이 책은 `cases m`을 남겨 종이 증명의 ‘구조체를 필드로 푼다’는 단계와 줄을 맞춘다. 그러므로 표의 마지막 줄은 여기서 Lean이 쓰는 원리가 아니다. `cases m` 뒤에는 양변이 글자 그대로 같은 구조체다. ‘모양과 모든 원소가 같으면 행렬이 같다’를 보조정리로 세우려면 먼저 `rows`와 `cols`가 같다는 등식이 필요하다. 그 전에는 두 `entry` 함수의 타입부터 다르기 때문이다.

식과 정리의 타입은 `#check`로 확인한다. 둘째 줄은 `Fin 3`이 타입이라고 답한다. 첫째와 셋째 줄은 정리도 타입을 가진다는 것을 보여 준다. 정리 `transpose_twice`는 모든 행렬 `m`에 대해 `transpose (transpose m) = m`이라는 명제를 증명하는 값이다. 행렬 하나를 인자로 주면 그 행렬에 대한 등식의 증명이 나오며, 셋째 줄이 그 예다. 정리는 ‘모든 `m`’을 말하는 함수처럼 쓰인다.

```lean (name := checks)
#check @transpose_twice
#check Fin 3
#check transpose_twice A
```

```leanOutput checks
transpose_twice : ∀ (m : Matrix), transpose (transpose m) = m
```

```leanOutput checks
Fin 3 : Type
```

```leanOutput checks
transpose_twice A : transpose (transpose A) = A
```

이제 식이다. 정의 1.1의 세 모양은 데이터 타입 `Expr`의 세 생성자로 간다. `inductive`는 새 데이터 타입을 선언하고, 아래 줄마다 값을 만드는 방법 하나를 적는다. 생성자 `lit`은 행렬을, `var`은 이름을, `trans`는 자식 식 하나를 받는다. 자식은 같은 타입 `Expr`이어도 되므로 유한한 나무를 얼마든지 쌓을 수 있다. 환경은 이름을 행렬로 보내는 함수다. `abbrev`는 타입에 짧은 별칭을 붙이고, `Env`와 `String → Matrix`는 Lean에게 같은 타입이다.

```lean (name := Expr)
inductive Expr where
  | lit (matrix : Matrix)
  | var (name : String)
  | trans (child : Expr)
```

```lean (name := Env)
abbrev Env := String → Matrix
```

정의 1.2의 세 등식은 `value`의 세 줄이 된다. 패턴 매칭은 식이 어느 생성자로 만들어졌는지에 따라 줄을 고르고, 생성자의 인자에 이름을 붙인다. 셋째 줄은 자기 자신 `value ρ e`를 자식 `e`에서 부른다. 인자가 자식으로 작아지므로 Lean이 종료를 알아본다. 이런 정의 방식을 구조적 재귀라 한다. 세 줄을 등식으로 쓴 세 정리는 정의를 펼치면 곧 같은 항이어서 `rfl`이다.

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

식의 이름은 생성자 앞에 점을 붙여 쓴다. `.trans (.var "x")`는 `Expr.trans (Expr.var "x")`의 줄임이며, 타입을 Lean이 알 수 있을 때 쓴다. 아래는 표의 식 몇 개다. 환경 `ρA`와 `ρD`는 `x`에만 첫 인자를 주고 나머지 이름에는 둘째 인자를 주는 함수로 만든다. `if … then … else`가 이름이 `"x"`인지 가르고, `==`는 두 문자열을 비교한다.

```lean (name := exprs)
def tx : Expr := .trans (.var "x")
def tD : Expr := .trans (.lit D)
```

```lean (name := inputs)
def inputs (x y : Matrix) : Env :=
  fun name => if name == "x" then x else y

def ρA : Env := inputs A D
def ρD : Env := inputs D D
```

식 `doubleT`는 $`T(T(x))`이다. 두 환경에서 값을 구하면 §1.4 표의 끝줄과 같다.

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

첫 줄이 $`τ(τ(A))=A`, 둘째 줄이 $`τ(τ(D))=D`이다. 두 환경의 값일 뿐이므로 일반 정리는 따로 필요하다. 정리 1.3 (나)가 그 일반 정리이며, 증명은 종이의 세 등호를 한 줄의 `rw` 세 단계로 옮긴 것이다. `rw [h]`는 목표에서 등식 `h`의 왼쪽 변과 맞는 부분을 찾아 오른쪽 변으로 바꾼다. 바꾼 결과 양변이 (환원 가능한 정의를 펼치는 정도까지) 글자 그대로 같은 항이 되면 `rw`가 `rfl`로 저절로 닫는다. 그렇지 않으면 고쳐 쓴 목표가 남으므로 증명이 더 필요하다. 2장의 몇몇 증명처럼 정의를 더 펼쳐야 성립하는 목표라면 `rfl`을 따로 적어 닫는다. 종이의 $`m=v_ρ(e)`가 Lean에서는 `value ρ e`다.

```lean (name := value_trans_trans)
theorem value_trans_trans (ρ : Env) (e : Expr) :
    value ρ (.trans (.trans e)) = value ρ e := by
  rw [value_trans, value_trans, transpose_twice]
```

:::disclosure
Lean 4 형식화 · `Chapter01.value_trans_trans`

동반 모듈 `ToyJaxBook.Core.Ch01`은 모든 환경과 식에 대해 `value_trans_trans`를 증명한다. [전체 증명 보기](lean/Ch01.html#value_trans_trans).
:::

각 줄이 목표를 어떻게 바꾸는지 따라가자. Lean은 `.trans (.trans e)`를 목표에서 `e.trans.trans`로 보여 준다. 같은 식이다.

:::table +header
*
  * 시점
  * 목표
  * 종이의 등호
*
  * 시작
  * `value ρ e.trans.trans = value ρ e`
  * $`v_ρ(T(T(e)))=v_ρ(e)`
*
  * `rw [value_trans]` 한 번
  * `transpose (value ρ e.trans) = value ρ e`
  * $`v_ρ(T(T(e)))=τ(v_ρ(T(e)))`
*
  * `rw [value_trans]` 두 번
  * `transpose (transpose (value ρ e)) = value ρ e`
  * $`τ(v_ρ(T(e)))=τ(τ(v_ρ(e)))`
*
  * `rw [transpose_twice]`
  * `value ρ e = value ρ e`, `rfl`로 닫힌다.
  * $`τ(τ(m))=m`, 정리 1.3 (가)
:::

첫 `rw [value_trans]`가 바꾸는 자리는 목표에서 패턴 `value ?ρ (.trans ?e)`와 맞는 가장 바깥의 식이다. 이 식의 `?e`는 `.trans e`여서 결과에 `value ρ e.trans`가 남고, 같은 규칙을 한 번 더 쓰면 그 자리도 바뀐다. 이 증명을 `transpose_twice (value ρ e)`라는 증명 항으로 줄여 쓸 수도 있다. `transpose_twice (value ρ e)`의 타입이 `transpose (transpose (value ρ e)) = value ρ e`이고, `value`의 정의를 펼치면 목표와 같은 항이기 때문이다([C01-VALUE](chapter-01/index.html#C01-VALUE)). 종이 증명에서 ‘$`T(e)`의 값은 $`e`의 값에만 달렸다’고 한 말은 `value`의 셋째 줄이 `value ρ e`만 쓴다는 사실이며, 위의 두 `rw`가 그 줄을 쓴다.

마지막으로 경계 사례를 Lean에서 본다. 원소가 없는 행렬을 쓰려면 `entry` 자리에 아무 좌표도 받지 못한다는 사실을 적어야 한다. `Fin 0`에는 값이 하나도 없다. `i.elim0`는 “`Fin 0`의 값이 있다면 무엇이든 만들 수 있다”는 뜻이다. 아래 세 행렬이 §1.5의 $`Z_{0×3}`, $`Z_{3×0}`, $`Z_{0×0}`이고, 마지막 줄은 $`τ(Z_{0×3})`을 본다.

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

$`Z_{0×3}`과 $`Z_{0×0}`의 행 목록은 둘 다 빈 목록이고 모양만 다르다. 마지막 줄은 $`τ(Z_{0×3})`이 $`Z_{3×0}`이라는 증거다. 끝으로 가짜 변환의 시험을 Lean으로 하자. `twice`는 입력 $`m`을 모든 이름에 주는 환경 `fun _ => m`에서 $`T(T(x))`의 값을 보고, `once`는 $`T(x)`의 값을 본다. 출력의 한 줄이 한 입력이며, §1.2의 표가 그대로 나온다.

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

첫 줄에서 $`P`는 두 값이 같고, 둘째 줄에서 $`A`는 모양이 다르며, 셋째 줄에서 $`Q`는 모양이 같지만 원소가 다르다. 이 세 줄이 가짜 변환의 반례를 계산으로 확인한 것이고, 옳음의 증명은 위의 `value_trans_trans`다.

세 줄의 관찰을 정리로 적을 수도 있다. `.1`과 `.2`는 쌍의 첫째와 둘째 성분, 곧 모양과 행 목록이다. 양변이 구체적인 값이므로 `decide`가 계산해서 명제가 참임을 확인한다.

```lean
theorem undetected : once P = twice P := by decide
theorem shape_detects : (once A).1 ≠ (twice A).1 := by decide
theorem entry_detects : (once Q).1 = (twice Q).1 ∧ (once Q).2 ≠ (twice Q).2 := by decide
```

# 더하려면 모양이 맞아야 한다
%%%
tag := "ch01-s7"
%%%

이 장의 정리는 전치만 있는 식에 대한 것이다. 이 책이 끝까지 쓰는 식 $`E`에는 덧셈이 있다. 2장은 잎 $`x` 자리에 $`x+⟨B⟩`를 끼운 $`E=T(T(x+⟨B⟩))`를 쓴다. 여기서 $`B`는 모든 원소가 1인 $`2×3` 행렬이고, 행렬의 합은 같은 모양의 두 행렬을 좌표별로 더한 것이다.

```lean (name := matrixB)
def B : Matrix := ⟨2, 3, fun _ _ => 1⟩
```

$`ρ_A`에서 $`x`의 값은 $`A`이고 $`A`와 $`B`는 둘 다 $`2×3`이므로 좌표마다 $`A[i,j]+1`을 더해 합 $`S`를 얻는다. $`S`의 행은 \[−1, 0, 1\], \[2, 3, 4\]이다. 한편 $`ρ_D`에서는 $`x`의 값이 $`3×1`인 $`D`이고 $`B`는 $`2×3`이어서 좌표를 짝지을 수 없다. 행의 수 3과 2, 열의 수 1과 3이 모두 다르다. 합이 없으므로, 식 $`x+⟨B⟩`는 이 환경에서 값을 내지 못한다.

이 일이 정리 1.3을 어떻게 건드리는지 정확히 말해 보자. 정리 (나)의 증명은 $`m=v_ρ(e)`라는 행렬이 있다고 했다. 덧셈이 들어가면 $`e=x+⟨B⟩`의 값이 $`ρ_D`에서 존재하지 않으므로 이 한 줄이 서지 않는다. 정리 1.3은 $`E`에 대해서는 아무것도 말하지 않는다. 덧셈을 더하고도 두 전치를 지워도 되는지를 말하려면 ‘값이 없다’는 결과를 정의에 넣고, 그 결과가 두 전치를 어떻게 통과하는지 정해야 한다. 2장이 평가 결과로 값과 오류를 모두 허용하고, 4장이 그 위에서 $`E`의 두 전치를 지운다.

이 장의 한계도 적어 둔다. 원소는 정수여서 부동소수점의 반올림이나 정수 넘침은 다루지 않는다. 모든 이름에 행렬을 주는 환경을 쓰므로 ‘정의되지 않은 이름’이라는 실패도 없다. 행렬의 곱, 역행렬, 3차원 이상의 텐서는 이 책의 범위 밖이다. NumPy나 JAX와 달리 이 책의 언어는 브로드캐스팅을 하지 않는다. 1×3 행렬과 2×3 행렬의 덧셈은 여기서 모양 오류이지만, JAX라면 그 행을 반복해 더한다. 실제 라이브러리 수준의 행렬 이론은 Lean의 수학 라이브러리 Mathlib가 가지고 있다. Mathlib는 행렬을 행 색인과 열 색인을 타입으로 가진 함수로 두며, `Matrix.transpose_transpose`가 정리 1.3 (가)와 같은 법칙을 말한다. 이 책은 모양이 값으로 존재해야 2장의 오류에 담을 수 있으므로 모양을 필드로 가진 구조체를 쓴다. 이 장의 나머지 구조, 곧 식을 나무로 두고 값을 재귀로 읽는 구조는 PL 1장이 정수 식에 하는 일을 행렬로 옮긴 것이다.

이 책이 어디로 가는지도 한 번 적어 둔다. 같은 $`E`가 장마다 새 관점으로 다시 나온다.

:::table +header
*
  * 장
  * 더하는 것
  * $`E`에 대해 묻는 것
*
  * 1
  * 리터럴, 이름, 전치와 값
  * $`T(T(x))`의 두 전치를 모든 입력에서 지워도 되는가?
*
  * 2
  * 덧셈과 첫 오류
  * $`x=D`이면 $`E`는 어떤 오류를 내는가?
*
  * 3
  * 재작성 규칙과 최적화
  * 두 전치를 지운 식이 같은 값과 같은 오류를 내는가?
*
  * 4
  * 스택 기계
  * 접은 식을 명령으로 옮기면 중간값은 어디에 남는가?
*
  * 5
  * 코드 생성
  * 생성한 코드 뒤에 무엇을 붙여도 소스의 약속이 지켜지는가?
:::

# 이 장에서 새로 소개한 Lean 구성 요소
%%%
tag := "ch01-s8"
%%%

종류별로 이름과 한 줄 설명만 적는다.

:::table +header
*
  * 종류
  * 이름
  * 한 줄 설명
*
  * 선언
  * `structure`
  * 필드를 가진 값의 타입을 선언한다(`Matrix`). 필드는 `m.rows`처럼 읽는다.
*
  * 선언
  * `inductive`(데이터 타입)
  * 생성자로 값을 만드는 타입을 선언한다(`Expr`). 자기 타입의 자식을 가지면 유한한 나무가 된다.
*
  * 선언
  * `def`, 패턴 매칭, 구조적 재귀
  * 함수를 정의한다. 생성자별로 줄을 쓰고 자식에서 자기를 다시 부른다(`value`).
*
  * 선언
  * `abbrev`
  * 타입이나 값에 짧은 이름을 붙인다(`Env`).
*
  * 선언
  * `theorem`, `by`
  * 이름 붙은 명제와 그 증명을 선언한다. 전술로 쓸 때는 `by` 뒤에 적는다.
*
  * 타입
  * `Nat`, `Int`, `Fin n`
  * 자연수, 정수, 0 이상 $`n` 미만의 자연수. 좌표의 범위를 타입에 담는다.
*
  * 표기
  * `⟨…⟩`, `fun … => …`
  * 구조체 값을 필드 순서로 만들고, 이름 없는 함수를 쓴다.
*
  * 표기
  * `if … then … else`, `==`
  * 조건에 따라 값을 고르고, 두 값을 비교한다.
*
  * 명령
  * `#eval`, `#check`
  * 식을 계산해 출력하고, 식의 타입이나 명제를 보여 준다.
*
  * 전술과 증명 항
  * `rfl`
  * 양변이 정의를 펼쳐 같은 항이면 닫는다.
*
  * 전술과 증명 항
  * `rw [h]`
  * 목표에서 등식 `h`의 왼쪽 변을 오른쪽 변으로 바꾼다. 양변이 (환원 가능한 정의를 펼치는 정도까지) 글자 그대로 같아지면 `rfl`로 닫고, 그렇지 않으면 고쳐 쓴 목표가 남는다.
*
  * 전술과 증명 항
  * `cases`
  * 구조체를 필드로 푼다. 이 장에서는 `cases m`만 쓴다.
*
  * 전술과 증명 항
  * `decide`
  * 구체적인 값으로 이루어진 명제를 계산해서 참이면 닫는다.
*
  * 전술과 증명 항
  * `.trans`, 정리의 적용
  * 등식 둘을 잇고(`a = b`, `b = c`에서 `a = c`), 이미 증명한 정리에 인자를 줘서 증명 자리에 쓴다.
:::

이 장의 연습 문제는 장 끝의 두 절 [연습](chapter-01/index.html#ch01-exercises)과 [과제](chapter-01/index.html#ch01-homework)에 있고, 풀이는 [풀이](chapter-01/index.html#ch01-solutions) 절에 모았다.

# 연습
%%%
tag := "ch01-exercises"
number := false
%%%

연습 문제마다 종이 부분과 Lean 부분이 있다. 종이에서 먼저 계산하거나 논증하고, 같은 내용을 Lean으로 확인한다. Lean 부분은 시작 파일의 `sorry`를 채우는 일이며, 검사기가 답을 확인한다.

Lean 설치와 실습 파일 받기는 [장 첫머리](chapter-01/index.html)에 있다. 아래 첫 두 줄은 `pilot/` 폴더로 들어가 장 모듈을 한 번 빌드한다. 나머지 두 줄은 실습 하나의 순서다. 시작 파일을 새 이름으로 복사하고, 복사본을 고친 뒤 검사기를 돌린다.

```
cd pilot
lake build
cp -n exercises/01/C01-CALC.lean MyC01Calc.lean
python3 check_exercise.py C01-CALC MyC01Calc.lean
```

`cp -n`은 이미 있는 파일을 덮어쓰지 않는다. PowerShell에서는 복사 줄을 `Copy-Item 원본 사본`으로 바꾸고, 사본에는 아직 없는 새 파일 이름을 쓴다. 고치지 않은 시작 파일은 `sorry` 때문에 검사에 실패하고, 답이 맞으면 검사기가 `C01-CALC PASS`를 출력한다. 실패하면 메시지가 가리키는 줄을 고치고 다시 검사한다.

## C01-CALC · 열의 전치
%%%
tag := "C01-CALC"
%%%

$`D`의 전치 $`τ(D)`를 종이에서 먼저 계산한다. 모양과 행 목록을 `ex1`에 적고, Lean이 계산한 `view (transpose D)`가 `ex1`과 같다는 정리 `ex1_check`를 증명한다. `ex1`의 형식은 `view`의 출력과 같다. 모양(행의 수, 열의 수)과 행의 목록이다.

```
cp -n exercises/01/C01-CALC.lean MyC01Calc.lean
python3 check_exercise.py C01-CALC MyC01Calc.lean
```

[풀이](chapter-01/index.html#sol-C01-CALC)

:::disclosure
힌트 · 축부터

$`D`는 $`3×1`이다. 전치하면 모양이 무엇이 되고, $`τ(D)[0,j]`는 $`D`의 어느 원소를 읽는가?
:::

## C01-PROBE · 가짜 전치를 가르는 입력
%%%
tag := "C01-PROBE"
%%%

$`T(T(x))`를 $`T(x)`로 바꾸는 가짜 최적화를 시험한다. §1.6의 `twice m`은 입력 `m`에서 $`T(T(x))`의 값, `once m`은 $`T(x)`의 값이며 둘 다 `view` 형식이다. 아래 세 입력을 직접 고르고, 입력마다 두 값을 종이에서 먼저 계산해 `p₁`, `p₂`, `p₃`에 적는다. 쌍의 첫째는 `once`의 값, 둘째는 `twice`의 값이다.

1. 가짜 변환이 들키지 않는 입력 `m₁`. 본문의 `P`는 쓰지 않는다.
1. 모양으로 들키는 입력 `m₂`.
1. 모양은 같고 원소로 들키는 입력 `m₃`.

종이에서는 세 쌍의 두 값을 비교해, 첫째 쌍은 같고 둘째 쌍은 모양이 다르며 셋째 쌍은 모양이 같지만 어느 좌표 한 쌍에서 원소가 다름을 확인한다. 원소가 다른 좌표는 $`τ(m_3)[i,j]=m_3[j,i]`로 설명한다. Lean에서는 정리 `probe₁`, `probe₂`, `probe₃`가 계산이 맞는지 확인하고, 검사기는 세 입력이 요구한 방식으로 가짜를 드러내는지도 본다.

```
cp -n exercises/01/C01-PROBE.lean MyC01Probe.lean
python3 check_exercise.py C01-PROBE MyC01Probe.lean
```

[풀이](chapter-01/index.html#sol-C01-PROBE)

:::disclosure
힌트 · §1.5의 네 진술

어떤 행렬이 $`τ(m)=m`을 만족하는가? 정사각이 아닌 행렬은 무엇으로 들키는가? 같은 모양에서 원소로 들키려면 어느 두 좌표의 원소가 달라야 하는가?
:::

## C01-GOAL · 세 번 전치
%%%
tag := "C01-GOAL"
%%%

정리 1.3 (가)를 쓸 자리를 하나 골라 세 번의 전치를 한 번으로 줄인다. 종이에서는 $`τ(τ(τ(m)))=τ(m)`이 정리 1.3 (가)를 어느 행렬에 쓴 것인지 적고, Lean에서는 `transpose_three`를 증명한다.

```
cp -n exercises/01/C01-GOAL.lean MyC01Goal.lean
python3 check_exercise.py C01-GOAL MyC01Goal.lean
```

[풀이](chapter-01/index.html#sol-C01-GOAL)

:::disclosure
힌트 · 어느 행렬에 쓰는가

`transpose_twice`는 모든 행렬에 쓸 수 있다. 어떤 행렬에 쓰면 목표의 왼쪽 변이 나오는가?
:::

## C01-COORD · 좌표 하나 읽기
%%%
tag := "C01-COORD"
%%%

§1.5의 단계 2를 Lean으로 쓴다. 두 번 전치한 행렬의 좌표 `(i, j)`는 원래 행렬의 같은 좌표다. 정리 `coordinate`를 증명하고, `rfl`로 닫히는 이유를 `transpose`의 정의로 설명한다.

```
cp -n exercises/01/C01-COORD.lean MyC01Coord.lean
python3 check_exercise.py C01-COORD MyC01Coord.lean
```

[풀이](chapter-01/index.html#sol-C01-COORD)

:::disclosure
힌트 · 정의를 펼친다

`(transpose m).entry i j`는 `transpose`의 정의를 펼치면 무엇이 되는가? 같은 펼침을 두 번 하면?
:::

## C01-VALUE · 식의 세 번 전치
%%%
tag := "C01-VALUE"
%%%

정리 1.3 (나)를 한 번 써서 식에 대한 진술을 얻는다. [C01-GOAL](chapter-01/index.html#C01-GOAL)의 식 버전이다. 종이에서는 $`v_ρ(T(T(T(e))))=v_ρ(T(e))`가 정리 1.3 (나)를 어느 식에 쓴 것인지 적고, Lean에서는 `value_three`를 증명한다.

```
cp -n exercises/01/C01-VALUE.lean MyC01Value.lean
python3 check_exercise.py C01-VALUE MyC01Value.lean
```

[풀이](chapter-01/index.html#sol-C01-VALUE)

:::disclosure
힌트 · 어느 식에 쓰는가

`value_trans_trans`의 왼쪽 변 `value ρ (.trans (.trans e))`가 목표의 왼쪽 변과 같아지려면 `e` 자리에 어떤 식이 와야 하는가?
:::

# 과제
%%%
tag := "ch01-homework"
number := false
%%%

과제는 언어를 넓힌다. 식에 정수 배율을 가진 스칼라곱 $`a·e`를 더한다. $`a·e`의 값은 모양을 그대로 두고 모든 원소에 정수 $`a`를 곱한 행렬이다. 이 과제는 책 전체의 줄기다. 2·3장은 $`a·e`의 오류 규칙을, 5장은 $`a·e`를 지나는 순회를, 6장은 `scale` 명령을, 7장은 $`a·e`의 번역을 더한다.

행렬의 스칼라곱은 `scaleMatrix`다. 뒤 장의 과제도 이 정의를 그대로 쓴다.

```lean
def scaleMatrix (a : Int) (m : Matrix) : Matrix :=
  ⟨m.rows, m.cols, fun i j => a * m.entry i j⟩
```

확장 언어 `SExpr`와 그 값 `svalue`는 과제의 Lean 파일마다 따로 정의한다. 학습자 프로젝트의 선언과 이름이 겹치지 않도록 각 파일은 자기 이름공간(`C01Scale` 등)을 쓴다. 2장은 덧셈까지 갖춘 자기 `SExpr`를 정의한다.

:::disclosure
뒤 장이 쓰는 공용 정리

[C01-SWAP](chapter-01/index.html#C01-SWAP)의 둘째 정리는 학습자 프로젝트에 `transpose_scale`이라는 이름으로 들어 있고, 2장 이후의 스칼라곱 과제가 이 이름으로 쓴다. C01-SWAP 문항을 푼 뒤에 펼친다.

```lean
theorem transpose_scale (a : Int) (m : Matrix) :
    transpose (scaleMatrix a m) = scaleMatrix a (transpose m) := rfl
```
:::

## C01-SCALE · 값의 등식 하나
%%%
tag := "C01-SCALE"
%%%

시작 파일의 `svalue`는 `value`와 같은 세 줄에 넷째 줄 `.scale`을 더한 것이다. 종이에서는 정의 1.2의 형식으로 $`v_ρ(a·e)=…`를 쓴다. Lean에서는 `sorry`로 비운 넷째 줄을 쓴다.

```
cp -n exercises/01/C01-SCALE.lean MyC01Scale.lean
python3 check_exercise.py C01-SCALE MyC01Scale.lean
```

[풀이](chapter-01/index.html#sol-C01-SCALE)

:::disclosure
힌트 · 셋째 줄을 본뜬다

$`a·e`의 값은 자식 $`e`의 값 하나로 정해진다. 셋째 줄 `.trans`와 같은 꼴로 쓰고, 행렬을 $`a`배 하는 함수 `scaleMatrix`를 쓴다.
:::

## C01-SWAP · 좌표 하나로 증명하기
%%%
tag := "C01-SWAP"
%%%

$`a`배 한 행렬을 전치한 것과 전치한 행렬을 $`a`배 한 것은 같다. 종이에서는 모양이 $`r×c`인 $`m`과 좌표 $`(i,j)`($`0≤i<c`, $`0≤j<r`)를 잡고, $`τ(a·m)`과 $`a·τ(m)`의 모양과 $`(i,j)`의 원소를 각각 계산한다. Lean에서는 같은 계산이 어느 정의를 펼치면 되는지 찾아 모양 보존 `scale_shape`와 `transpose_scale`을 `rfl`로 닫는다.

```
cp -n exercises/01/C01-SWAP.lean MyC01Swap.lean
python3 check_exercise.py C01-SWAP MyC01Swap.lean
```

[풀이](chapter-01/index.html#sol-C01-SWAP)

:::disclosure
힌트 · 두 정의를 펼친다

`transpose`와 `scaleMatrix`를 한 번씩 펼치면 두 쪽은 각각 어떤 익명 생성자 값이 되는가?
:::

## C01-ORDER · `T(a·e)`와 `a·T(e)`
%%%
tag := "C01-ORDER"
%%%

모든 환경에서 두 식 $`T(a·e)`와 $`a·T(e)`의 값이 같음을 보인다. 종이에서는 $`m=v_ρ(e)`를 잡고 [C01-SWAP](chapter-01/index.html#C01-SWAP)의 등식 $`τ(a·m)=a·τ(m)`을 쓴다. Lean에서는 `value_trans_scale`을 증명한다. C01-SWAP 문항의 정리는 학습자 프로젝트에 `transpose_scale`로 들어 있다.

```
cp -n exercises/01/C01-ORDER.lean MyC01Order.lean
python3 check_exercise.py C01-ORDER MyC01Order.lean
```

[풀이](chapter-01/index.html#sol-C01-ORDER)

:::disclosure
힌트 · 한 겹 펼친다

정리 1.3 (나)의 증명처럼 $`e`에 대한 경우 나눔은 필요 없다. 양변의 `svalue`를 한 겹씩 펼치면 어떤 행렬 등식이 남는가?
:::

## C01-HAND · 손계산을 Lean으로
%%%
tag := "C01-HAND"
%%%

$`2·A`를 종이로 계산한다. $`A`의 모든 원소를 두 배 한 행렬의 모양과 행을 `hw4a`에 적는다. 그다음 그 행렬을 전치한 $`τ(2·A)`의 모양과 행을 `hw4b`에 적는다. 형식은 `view`의 출력과 같다([C01-CALC](chapter-01/index.html#C01-CALC) 참고). Lean은 `rfl`로 계산이 맞는지 확인한다.

```
cp -n exercises/01/C01-HAND.lean MyC01Hand.lean
python3 check_exercise.py C01-HAND MyC01Hand.lean
```

[풀이](chapter-01/index.html#sol-C01-HAND)

:::disclosure
힌트 · 원소마다 두 배

$`A`의 행은 \[−2, −1, 0\], \[1, 2, 3\]이다. 두 배 한 뒤의 전치는 $`2·τ(A)`와 같고, $`τ(A)`의 행은 §1.2에서 읽었다.
:::

## C01-ZERO · `0·e`는 상수가 아니다
%%%
tag := "C01-ZERO"
%%%

$`0·e`는 영행렬이지만 모양은 $`e`의 값을 따른다. $`0·x`를 모양이 $`1×1`인 영행렬 리터럴 `zeroLit`으로 바꾸는 변환을 모든 환경에 적용할 수 없음을 보인다. 환경 $`ρ_A`에서 두 식의 값의 모양을 종이에서 먼저 구해 `hw5a`, `hw5b`에 적고 `rfl`로 확인한다. `shape`는 모양(행의 수, 열의 수)을 돌려준다.

종이에서는 두 모양이 다르면 두 값이 같은 행렬이 아니라는 데서 출발해, $`ρ_A`에서 $`0·x`와 `zeroLit`의 결과가 다르므로 이 변환을 모든 환경에 적용할 수 없다고 논증한다. $`x`가 $`1×1` 행렬인 환경에서는 두 결과가 일치할 수 있다. 변환이 옳으려면 모든 환경에서 같아야 하므로 환경 하나의 불일치로 충분하다.

```
cp -n exercises/01/C01-ZERO.lean MyC01Zero.lean
python3 check_exercise.py C01-ZERO MyC01Zero.lean
```

[풀이](chapter-01/index.html#sol-C01-ZERO)

:::disclosure
힌트 · 모양은 어디서 오는가

$`ρ_A`에서 $`x`의 값은 무엇이고 그 모양은 무엇인가? 리터럴의 값은 환경에 따라 달라지는가?
:::

# 풀이
%%%
tag := "ch01-solutions"
number := false
%%%

## C01-CALC
%%%
tag := "sol-C01-CALC"
%%%

$`D`는 $`3×1`이고 행이 \[2\], \[1\], \[0\]이다. 전치는 $`1×3`이고 $`τ(D)[0,j]=D[j,0]`이므로 행 하나 \[2, 1, 0\]이다. `rfl`은 양변이 계산으로 같은 값이 되는지만 확인한다.

```lean -keep
def ex1 : (Nat × Nat) × List (List Int) := ((1, 3), [[2, 1, 0]])

theorem ex1_check : view (transpose D) = ex1 := rfl
```

## C01-PROBE
%%%
tag := "sol-C01-PROBE"
%%%

첫째 입력은 $`1×1` 행렬이다. $`1×1` 행렬은 전치해도 그대로인 대칭 행렬이므로 가짜 변환이 들키지 않는다. 두 값이 모두 `((1, 1), [[5]])`다.

둘째 입력은 $`1×2` 행렬 \[0, 1\]이다. 전치하면 $`2×1` 행렬 \[0\], \[1\]이 되므로 `once`의 모양은 (2, 1), `twice`의 모양은 (1, 2)로 다르다.

셋째 입력은 정사각이고 $`m_3[0,1]=1`, $`m_3[1,0]=3`이다. `once m₃`의 좌표 (0, 1)은 $`τ(m_3)[0,1]=m_3[1,0]=3`이고 `twice m₃`의 (0, 1)은 $`m_3[0,1]=1`이다. 모양은 둘 다 (2, 2)다. `rfl`은 쌍의 두 성분이 `p₁`, `p₂`, `p₃`에 적은 값과 계산으로 같은지 확인한다.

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

`transpose_twice`를 행렬 `transpose m`에 쓰면 `transpose (transpose (transpose m)) = transpose m`이 곧바로 나온다. 왼쪽 변의 앞 두 전치가 `transpose_twice`의 왼쪽 변이고, 마지막 하나는 인자 `transpose m`의 일부다. 종이로 쓰면 정리 1.3 (가)를 $`m` 대신 $`τ(m)`에 쓴 것이다.

```lean -keep
theorem transpose_three (m : Matrix) :
    transpose (transpose (transpose m)) = transpose m := transpose_twice (transpose m)
```

## C01-COORD
%%%
tag := "sol-C01-COORD"
%%%

`(transpose (transpose m)).entry i j`는 `(transpose m).entry j i`로, 이어서 `m.entry i j`로 계산된다. `transpose`의 정의가 새 `entry`를 `fun i j => m.entry j i`로 주기 때문이며, 두 번 쓰면 원래 좌표로 돌아온다.

```lean -keep
theorem coordinate (m : Matrix) (i : Fin m.rows) (j : Fin m.cols) :
    (transpose (transpose m)).entry i j = m.entry i j := rfl
```

## C01-VALUE
%%%
tag := "sol-C01-VALUE"
%%%

`value_trans_trans`를 식 `.trans e`에 쓴다. 왼쪽 변이 `value ρ (.trans (.trans (.trans e)))`이고 오른쪽 변이 `value ρ (.trans e)`다. 종이로 쓰면 정리 1.3 (나)를 $`e` 대신 $`T(e)`에 쓴 것이다.

```lean -keep
theorem value_three (ρ : Env) (e : Expr) :
    value ρ (.trans (.trans (.trans e))) = value ρ (.trans e) :=
  value_trans_trans ρ (.trans e)
```

## C01-SCALE
%%%
tag := "sol-C01-SCALE"
%%%

종이의 등식은 $`v_ρ(a·e)=a·v_ρ(e)`이다. $`a·e`의 값은 자식 $`e`의 값 하나로 정해지므로 전치와 같은 꼴의 줄이다. Lean에서는 $`a·v_ρ(e)`가 `scaleMatrix a (svalue ρ e)`다. 자식에서 재귀를 한 번 부르므로 구조적 재귀가 그대로 성립한다.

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

왼쪽 $`τ(a·m)`은 모양이 $`c×r`이다. $`a·m`이 $`r×c`이고 전치가 축을 맞바꾸기 때문이다. 오른쪽 $`a·τ(m)`도 $`τ(m)`이 $`c×r`이고 $`a`배가 모양을 그대로 두므로 $`c×r`이다. 좌표 $`(i,j)`의 원소는 왼쪽이 $`(a·m)[j,i]=a·m[j,i]`이고 오른쪽이 $`a·τ(m)[i,j]=a·m[j,i]`이다. 두 원소가 같다.

Lean에서는 `transpose`와 `scaleMatrix`를 펼치면 두 쪽이 모두 `⟨m.cols, m.rows, fun i j => a * m.entry j i⟩`가 되어 `rfl`이 닫는다. 모양 보존 `scale_shape`도 `scaleMatrix`의 두 축 필드가 `m`의 것이어서 `rfl`이다.

```lean -keep
namespace C01Swap

theorem scale_shape (a : Int) (m : Matrix) : shape (scaleMatrix a m) = shape m := rfl

theorem transpose_scale (a : Int) (m : Matrix) :
    transpose (scaleMatrix a m) = scaleMatrix a (transpose m) := rfl

end C01Swap
```

## C01-ORDER
%%%
tag := "sol-C01-ORDER"
%%%

`svalue ρ (.trans (.scale a e))`는 정의를 펼치면 `transpose (scaleMatrix a (svalue ρ e))`이고, `svalue ρ (.scale a (.trans e))`는 `scaleMatrix a (transpose (svalue ρ e))`이다. 이것이 `transpose_scale`을 행렬 `svalue ρ e`에 쓴 결론이다. 종이에서 $`m=v_ρ(e)`를 잡고 $`τ(a·m)=a·τ(m)`을 쓰는 것과 같다. $`e`에 대한 경우 나눔이 필요 없는 이유는 정리 1.3 (나)와 같다.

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

$`ρ_A`에서 $`x`의 값은 $`A`이고 $`2×3`이다. $`0·x`는 모양을 그대로 두고 모든 원소에 0을 곱하므로 영행렬이지만 모양은 (2, 3)이다. `zeroLit`의 값은 리터럴 그대로이고 모양이 (1, 1)이다. 두 모양 (2, 3)과 (1, 1)이 다르므로 값이 다르다. 모든 원소가 0인 두 영행렬이라도 모양이 다르면 같은 행렬이 아니라는 §1.1의 말이 여기서 쓰인다.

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
