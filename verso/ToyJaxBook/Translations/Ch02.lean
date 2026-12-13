-- English SHA-256: 86209974b0f40aa2548cbbd94326ebf8f147c0df5f6a1e4a6f21b86b9e7a0fd9
-- Terminology SHA-256: a6f61349619b8ed0799e353349a301ef4d638a61e87ba2b955e3345bc950581c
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
*이 장에서.* 행렬 덧셈으로 식을 확장하고, 여덟 가지 첫 오류 평가 규칙을 귀납 술어로 정의한 뒤 재귀 평가기 `eval`과의 대응을 증명한다.

*선수 지식.* 1장의 행렬·모양·전치와 `rfl`, `rw`를 이용한 등식 증명.

*이어지는 내용.* 3장은 의미 동치를 정의하고 두 번 전치를 지우는 최적화기가 값과 첫 오류를 모두 보존함을 증명한다.
:::

*Lean 4* · [ToyJaxBook.Core.Ch02](lean/Ch02.html) (오류와 유도) · [전체 Lean 소스](lean/index.html)

1장에서 전치를 두 번 한 $`T(T(x))`에 $`x=A`를 넣으면 $`A`가 돌아왔다. 이번에는 그 자리에 덧셈을 넣어 $`T(T(x+⟨B⟩))`를 만든다. $`B`가 $`A`와 같은 모양이면 안쪽에서 합을 구할 수 있다. $`x`에 열벡터 $`D`를 넣어서 행과 열이 모두 어긋나면 바깥 전치는 무엇을 받는가? 더 큰 식의 양쪽에서 서로 다른 오류가 난다면 어느 쪽이 식 전체의 결과인가?

1장의 값 함수가 이상화된 계산기라면, 이 장의 평가 규칙은 그 계산기의 영수증이다. 계산이 끝났을 때 얻은 행렬이나 오류를 적고, 그 결과를 얻기 위해 어떤 부분식의 결과가 필요했는지도 적는다. 그 영수증을 아래에서 위로 읽어 결과를 검산한 뒤, 계산 함수가 언제나 같은 영수증을 만들 수 있음을 증명한다. 이 장을 마치면 덧셈이 들어간 식의 성공과 실패를 유도 나무로 적고, 그 규칙을 Lean의 귀납 술어로 옮겨 평가 함수와 일치함을 증명할 수 있다.

```lean -show
namespace Chapter02

open Chapter01 (Matrix shape transpose transpose_twice sample column view)
open Chapter01 (scaleMatrix transpose_scale)
```

# 덧셈과 모양 검사의 손계산
%%%
tag := "ch02-s1"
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
tag := "ch02-s2"
%%%

$`ρ_A`에서 $`E`가 끝났을 때 얻은 행렬 $`S`는 $`\mathrm{ok}(S)`로, $`ρ_D`에서 $`E`를 계산할 수 없었던 이유는 $`\mathrm{error}(\mathrm{mismatch}(3×1,2×3))`로 적는다. 행렬 값과 오류를 통틀어 _결과_라 부르고 $`R`로 쓴다. 일반적인 오류 $`\mathrm{mismatch}(p,q)`에서 $`p`는 왼쪽 값의 모양이고 $`q`는 오른쪽 값의 모양이다. 전치는 성공한 행렬에만 적용되므로 오류 안에 이미 기록된 두 모양은 바뀌지 않는다.

모양을 순서대로 기록하면 $`D+B`와 $`B+D`의 오류를 구별할 수 있다. 전자는 $`(3×1,2×3)`이고 후자는 $`(2×3,3×1)`이다. 합을 구할 수 있는 경우에 정수 덧셈의 순서를 바꾸어도 원소가 같은 것과 별개의 사실이다. 왼쪽과 오른쪽을 바꿔 쓴 식이 모든 환경에서 같은 결과를 준다고 주장하려면 실패의 경우도 확인해야 한다.

안쪽 덧셈이 두 개인 식을 보자. $`ρ_A`에서 $`(x+y)+(T(x)+y)`의 $`x`는 $`A`, $`y`는 $`D`다. 왼쪽 덧셈을 따로 보면 $`(2×3,3×1)`에서 실패한다. 오른쪽 덧셈을 따로 보면 $`T(x)`의 값 $`τ(A)`가 $`3×2`이므로 $`(3×2,3×1)`에서 실패한다. 바깥 덧셈에 두 행렬이 들어오는 경우는 없다. 두 실패 중 어느 것을 식 전체의 결과로 쓸지는 모양 검사만으로 정할 수 없다.

이 언어에서는 왼쪽을 먼저 평가한다. 왼쪽이 실패하면 그 오류를 결과로 삼는다. 왼쪽이 행렬을 낸 뒤에야 오른쪽을 평가한다. 오른쪽도 행렬을 내면 두 모양을 비교한다. 그래서 방금 식의 결과는 왼쪽 덧셈에서 나온 $`\mathrm{error}(\mathrm{mismatch}(2×3,3×1))`다. $`E`의 안쪽 덧셈에서는 양쪽이 잎이어서 모두 행렬을 내고, 두 모양을 비교하는 마지막 단계에서 처음 실패한다. 같은 ‘덧셈 오류’라는 말이 자식의 오류를 전달하는 일과 두 값을 검사해 새 오류를 만드는 일을 가리킬 수 있다.

판단 $`ρ⊢e⇓R`을 “환경 $`ρ`에서 식 $`e`를 평가하면 결과 $`R`을 얻는다”라고 읽는다. $`⇓`의 오른쪽에는 성공과 오류가 모두 올 수 있다. 이 표기는 PL 1장의 평가 판단과 대응 정리, 그리고 _The Hitchhiker’s Guide to Logical Verification_ 9.3절의 큰걸음 의미론에서 가져왔다. 한 판단은 식과 최종 결과를 한데 잇는다. 그 사이에 필요한 계산은 다음 절의 전제로 나타난다.

# 평가 규칙 여덟 개
%%%
tag := "ch02-s3"
%%%

가로줄 위에는 먼저 세워야 할 판단이나 확인할 조건을, 아래에는 그것으로 얻는 판단을 적는다. 위가 비어 있으면 다른 평가 판단 없이 바로 결론을 쓸 수 있다. 같은 글자가 한 규칙 안에 여러 번 나오면 같은 대상을 가리킨다. 특히 전제의 환경 $`ρ`가 결론에도 그대로 나타난다.

*정의 2.1 (첫 오류의 평가).* $`ρ⊢e⇓R`은 다음 여덟 규칙을 유한 번 사용해 결론으로 얻을 수 있다는 뜻이다. $`τ`는 정의 1.2의 행렬 전치다. 덧셈 규칙에서 두 값 $`a,b`가 같은 모양이면 $`\mathrm{sum}(a,b)`는 §2.1에서 정한 좌표별 합이다. $`\mathrm{shape}(a)`는 $`a`의 행과 열 수를 그 순서로 적은 모양이다.

$$`\dfrac{}{ρ⊢⟨m⟩⇓\mathrm{ok}(m)}\;\textsf{Lit}\qquad \dfrac{}{ρ⊢x⇓\mathrm{ok}(ρ(x))}\;\textsf{Var}`

_Lit_은 리터럴 안의 행렬을 꺼낸다. _Var_는 이름을 환경에서 읽는다. 환경이 모든 이름의 값을 주기 때문에 두 규칙에는 오류 경우가 없다. 이름마다 모양이 정해져 있지는 않다. 두 환경에서 _Var_의 결론은 같은 $`x`에 대해 다른 행렬을 돌려줄 수 있다.

$$`\dfrac{ρ⊢e⇓\mathrm{ok}(m)}{ρ⊢T(e)⇓\mathrm{ok}(τ(m))}\;\textsf{T-ok}\qquad \dfrac{ρ⊢e⇓\mathrm{error}(d)}{ρ⊢T(e)⇓\mathrm{error}(d)}\;\textsf{T-err}`

_T-ok_의 가로줄 위에 있는 $`m`은 자식 식의 결과다. 그 자식이 리터럴이든 큰 덧셈이든 행렬을 얻었다는 전제 하나를 세우면 전치할 수 있다. _T-err_에서는 같은 $`d`가 위아래에 등장한다. $`d`는 예전에 수행한 모양 검사의 기록이다. 전치가 오류에 새 모양을 써 넣는 규칙은 없다.

$$`\dfrac{ρ⊢l⇓\mathrm{error}(d)}{ρ⊢l+r⇓\mathrm{error}(d)}\;\textsf{L-err}\qquad \dfrac{ρ⊢l⇓\mathrm{ok}(a)\quad ρ⊢r⇓\mathrm{error}(d)}{ρ⊢l+r⇓\mathrm{error}(d)}\;\textsf{R-err}`

_L-err_로 끝내려면 왼쪽의 실패 유도 하나면 된다. 오른쪽 식 $`r`은 가로줄 아래에 남아 있지만 위에 그 식에 대한 전제가 없다. _R-err_로 끝내려면 왼쪽 성공의 유도와 오른쪽 실패의 유도가 모두 필요하다. 왼쪽의 값 $`a`는 결론에 등장하지 않는다. 그 값이 하는 일은 왼쪽에서 이미 끝내야 할 오류가 없다는 전제를 채우는 것이다.

$$`\dfrac{ρ⊢l⇓\mathrm{ok}(a)\quad ρ⊢r⇓\mathrm{ok}(b)\quad \mathrm{shape}(a)=\mathrm{shape}(b)}{ρ⊢l+r⇓\mathrm{ok}(\mathrm{sum}(a,b))}\;\textsf{A-ok}\qquad \dfrac{ρ⊢l⇓\mathrm{ok}(a)\quad ρ⊢r⇓\mathrm{ok}(b)\quad p=\mathrm{shape}(a), q=\mathrm{shape}(b)\quad p≠q}{ρ⊢l+r⇓\mathrm{error}(\mathrm{mismatch}(p,q))}\;\textsf{A-dim}`

_A-ok_과 _A-dim_에는 행렬을 얻은 판단 두 개와 모양 조건 하나가 있다. 모양이 같다는 것은 두 축이 각각 같다는 뜻이다. 둘 다 같으면 _A-ok_의 좌표별 합에 모든 좌표가 들어맞는다. 하나라도 다르면 _A-dim_로 새 오류를 만든다. 여기서 순서쌍의 첫째 모양은 늘 $`a`에서, 둘째 모양은 늘 $`b`에서 가져온다.

증명할 식을 받았을 때에는 먼저 바깥 마디를 본다. $`T(e)`의 결론이 필요하면 후보는 전치 규칙 두 개다. 그중 어느 규칙을 쓸 수 있는지는 자식에 대한 판단을 세우면 알 수 있다. $`l+r`에서는 우선 왼쪽 자식의 판단을 세운다. 그 결과가 오류면 왼쪽 실패 규칙만 필요하다. 성공을 얻었다면 오른쪽의 결과까지 조사한다. 오른쪽도 성공했을 때에만 모양이 같은지 확인해 마지막 두 규칙 중 하나를 고른다. 규칙을 결론이 정해진 뒤 그 결론의 근거를 찾아 올라가는 데도 쓰고, 작은 식에서 큰 식으로 결과를 찾아 내려가는 데도 쓸 수 있다.

규칙의 가로줄 위에 두 전제를 적은 순서 자체가 평가 순서를 정하지는 않는다. 종이에서 아래 전제를 먼저 읽어도 같은 규칙이다. 왼쪽 우선을 나타내는 결정은 오른쪽 오류 규칙에 _왼쪽 성공_을 요구하고, 왼쪽 오류 규칙에는 _오른쪽 전제_를 두지 않는 데 있다. 두 전파 규칙 모두에서 다른 쪽의 성공 조건을 빼 버리면, 두 자식이 모두 실패할 때 서로 다른 결론을 만들 수 있다. §2.6에서는 현재의 규칙들로 그런 일이 불가능함을 정리로 얻는다.

# 같은 식의 두 유도
%%%
tag := "ch02-s4"
%%%

$`ρ_A`에서 먼저 $`x`를 읽어 $`A`를 얻고 리터럴에서 $`B`를 얻는다. 두 모양 $`2×3`이 같으므로 _A-ok_의 결론을 쓸 수 있다. 이 결론을 첫 전치의 전제로, 첫 전치의 결론을 둘째 전치의 전제로 다시 쓴다. 두 전치의 합성에서 정리 1.3의 행렬 법칙을 써서 $`τ(τ(S))`를 $`S`로 읽는다.

$$`\dfrac{\dfrac{\dfrac{\dfrac{}{ρ_A⊢x⇓\mathrm{ok}(A)}\;\textsf{Var}\quad \dfrac{}{ρ_A⊢⟨B⟩⇓\mathrm{ok}(B)}\;\textsf{Lit}\quad 2×3=2×3}{ρ_A⊢x+⟨B⟩⇓\mathrm{ok}(S)}\;\textsf{A-ok}}{ρ_A⊢T(x+⟨B⟩)⇓\mathrm{ok}(τ(S))}\;\textsf{T-ok}}{ρ_A⊢E⇓\mathrm{ok}(τ(τ(S)))}\;\textsf{T-ok}`

이 나무의 맨 아래 판단은 무엇을 계산했는지 한 줄로 알려 준다. 맨 위의 두 잎은 원소의 출처를 기억하게 한다. 가령 $`S`의 둘째 행 첫째 열에 왜 $`2`가 왔느냐고 물으면 _A-ok_까지 올라가 $`A`의 $`1`과 $`B`의 $`1`을 찾는다. 전치 두 번이 그 좌표를 복원한다는 사실은 나무에서 마지막 두 규칙에 해당한다.

$`ρ_D`에서도 변수와 리터럴은 모두 성공한다. 이번에는 $`D`의 $`3×1`과 $`B`의 $`2×3`이 다르다. _A-dim_에서 처음 생긴 오류를 $`d=\mathrm{mismatch}(3×1,2×3)`이라 쓰자. 그 위를 둘러싼 전치 각각에는 _T-err_를 붙인다.

$$`\dfrac{\dfrac{\dfrac{\dfrac{}{ρ_D⊢x⇓\mathrm{ok}(D)}\;\textsf{Var}\quad \dfrac{}{ρ_D⊢⟨B⟩⇓\mathrm{ok}(B)}\;\textsf{Lit}\quad 3×1≠2×3}{ρ_D⊢x+⟨B⟩⇓\mathrm{error}(d)}\;\textsf{A-dim}}{ρ_D⊢T(x+⟨B⟩)⇓\mathrm{error}(d)}\;\textsf{T-err}}{ρ_D⊢E⇓\mathrm{error}(d)}\;\textsf{T-err}`

마지막 두 규칙을 지나도 $`d`에는 안쪽 덧셈의 두 모양이 그대로 들어 있다. $`T(D)`의 모양 $`1×3`이나 $`T(B)`의 모양 $`3×2`가 등장하지 않는 까닭은, 전치가 덧셈의 자식에 각각 붙은 것이 아니라 덧셈의 결과를 기다리기 때문이다. 실패 유도에서 바깥 전치가 둘로 늘어나도 모양 검사는 여전히 덧셈 자리 한 곳에서만 일어난다.

이번에는 이 실패하는 식을 바깥 덧셈의 왼쪽에 놓고 $`E+⟨A⟩`를 만든다. $`ρ_D`에서 바로 위의 유도를 _L-err_의 전제에 붙이면 끝난다. $`⟨A⟩`의 _Lit_ 판단은 참이지만 그 유도의 일부가 아니다. 같은 $`E`를 오른쪽에 놓은 $`⟨A⟩+E`에서는 _R-err_를 쓴다. 이제 왼쪽 리터럴을 읽었다는 판단과 실패한 $`E`의 판단이 둘 다 필요하다. 두 결론의 오류가 같아도 그 결과를 받기까지 필요한 전제는 다르다.

# Lean의 귀납 술어와 계산 함수
%%%
tag := "ch02-s5"
%%%

Lean에서는 `Chapter01.Matrix`와 `Chapter01.transpose`를 그대로 쓴다. `Chapter02.Expr`에는 1장과 같은 세 가지 모양에 더해 두 식을 받는 생성자 `add`가 있다. `Chapter02.Env`도 이름에서 행렬로 가는 함수다. 세 생성자만 쓰던 식을 이 네 생성자의 식으로 가져오는 일은 §2.7에서 다룬다. 우선 덧셈을 쓸 수 있는 식의 결과를 구하는 두 방법을 나란히 놓는다.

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

정의 2.1의 _A-ok_에서 모양의 등식 하나를 썼지만, Lean에서 그 전제는 행 수와 열 수의 등식 두 개로 나뉜다. _A-dim_의 `¬ (… ∧ …)`는 그 두 등식을 함께 얻을 수 없다는 뜻이다. 행과 열이 _둘 다_ 달라야 한다고 읽으면 §2.1의 한 축만 다른 입력에서 잘못된 규칙이 된다.

정의 2.1을 `Evaluates`로 옮긴다. `Evaluates ρ e R`의 타입은 `Prop`이다. 어떤 값을 계산해 담아 둘 데이터 타입을 만들 때와 같은 `inductive`를 쓰지만, 이번에 생성자가 만드는 것은 평가 판단의 증거다. 예를 들어 `transError`는 자식이 `.error d`를 낸 유도를 받아, 전치 식도 같은 오류를 낸다는 판단의 유도를 만든다. 이처럼 가능한 유도를 생성자로 정해 놓은 술어를 _귀납 술어_라 한다.

```lean
inductive Evaluates (ρ : Env) : Expr → Result → Prop where
  | lit (m : Matrix) : Evaluates ρ (.lit m) (.ok m)
  | var (x : String) : Evaluates ρ (.var x) (.ok (ρ x))
  | transOk {e : Expr} {m : Matrix} :
      Evaluates ρ e (.ok m) → Evaluates ρ (.trans e) (.ok (transpose m))
  | transError {e : Expr} {d : EvalError} :
      Evaluates ρ e (.error d) → Evaluates ρ (.trans e) (.error d)
  | addLeftError {l : Expr} (r : Expr) {d : EvalError} :
      Evaluates ρ l (.error d) → Evaluates ρ (.add l r) (.error d)
  | addRightError {l r : Expr} {a : Matrix} {d : EvalError} :
      Evaluates ρ l (.ok a) → Evaluates ρ r (.error d) → Evaluates ρ (.add l r) (.error d)
  | addOk {l r : Expr} {a b : Matrix} :
      Evaluates ρ l (.ok a) → Evaluates ρ r (.ok b) →
      (hr : a.rows = b.rows) → (hc : a.cols = b.cols) →
      Evaluates ρ (.add l r) (.ok (sumMatrix a b hr hc))
  | addMismatch {l r : Expr} {a b : Matrix} :
      Evaluates ρ l (.ok a) → Evaluates ρ r (.ok b) →
      ¬ (a.rows = b.rows ∧ a.cols = b.cols) →
      Evaluates ρ (.add l r) (.error (.shapeMismatch (shape a) (shape b)))
```

각 생성자의 화살표 앞은 종이 위 규칙의 전제이고 마지막 화살표 뒤는 결론이다. _Lit_과 _Var_는 `lit`과 `var`로, _T-ok_와 _T-err_는 `transOk`와 `transError`로 옮겼다. 덧셈의 _L-err_와 _R-err_는 `addLeftError`와 `addRightError`다. 두 자식이 성공했을 때는 _A-ok_에 `addOk`, _A-dim_에 `addMismatch`를 쓴다. 예를 들어 `addLeftError`에는 오른쪽 식 `r`을 적는 자리가 있지만 `r`의 유도를 넘길 자리는 없다. 생성자가 만드는 결론에 그 식이 필요하기 때문에 인자로 받아 둔다. 반면 `addRightError`에는 왼쪽이 `.ok a`가 된 증거를 놓을 자리가 하나 더 있다. 중괄호로 둘러싼 인자는 대개 전제나 목표에서 Lean이 찾는다. 결과의 오류 `d`가 이미 목표에 적혀 있을 때 같은 오류를 생성자에 한 번 더 써 줄 필요가 없는 이유다.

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

아래 네 등식은 평가 함수의 각 패턴에서 읽은 계산식을 꺼내 재사용할 수 있게 이름을 붙인 것이다. `bind`에는 앞 결과가 성공했을 때의 뒷계산을 함수로 준다. 앞 결과가 오류라면 그 함수를 부르지 않고 오류를 반환한다. `eval_add`의 두 `bind`는 두 전파 규칙이 필요한 전제와 맞아떨어진다. 3장과 5장에서도 같은 네 등식을 쓴다.

```lean
theorem eval_lit (ρ : Env) (m : Matrix) : eval ρ (.lit m) = .ok m := rfl

theorem eval_var (ρ : Env) (x : String) : eval ρ (.var x) = .ok (ρ x) := rfl

theorem eval_trans (ρ : Env) (e : Expr) :
    eval ρ (.trans e) = (eval ρ e).bind (fun m => .ok (transpose m)) := rfl

theorem eval_add (ρ : Env) (l r : Expr) :
    eval ρ (.add l r) =
      (eval ρ l).bind fun a => (eval ρ r).bind fun b => addMatrices a b := rfl
```

함수는 행렬 원소를 넣어 실행할 수 있고, 귀납 술어는 끝에 쓴 규칙과 전제 유도를 가리킬 수 있다. 예를 들어 함수에 $`E`와 $`ρ_D`를 주면 같은 모양 오류를 얻지만, 그 결과만 보아서는 어떤 규칙에서 처음 오류가 생겼는지 알 수 없다. 유도에서는 오류를 만든 _A-dim_와 그 오류를 두 번 전달한 _T-err_가 각각 한 마디다. 반대로 유도 나무를 손으로 그리지 않고도 함수로 큰 입력을 검산할 수 있다.

§2.4에서 얻은 두 유도를 Lean으로 적어 보자. `A`와 `D`는 1장의 `sample`과 `column`이고, `S`는 두 축이 같다는 증거를 주어 얻은 행렬이다. 두 환경 모두 `"x"` 이외의 이름에는 `D`를 준다. `inputs x y`는 이름 `"x"`에 `x`를, 다른 모든 이름에 `y`를 주는 환경이다.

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

성공 유도의 안쪽 합은 `addOk`로 세운다. 생성자가 요구하는 인자는 변수 유도, 리터럴 유도, 두 축의 등식이다. `rfl` 두 개는 이 입력에서 두 축이 각각 같은 자연수로 계산된다는 증거다. 그다음 두 번 전치해 얻는 유도의 결과를 정리 1.3으로 `.ok S`로 고친다.

```lean
theorem sum_ok : Evaluates ρA sumExpr (.ok S) :=
  .addOk (.var "x") (.lit B) rfl rfl

theorem example_ok : Evaluates ρA bigE (.ok S) := by
  have h := Evaluates.transOk (Evaluates.transOk sum_ok)
  rw [transpose_twice] at h
  exact h
```

`rw [transpose_twice] at h`는 현재 목표 대신 가정 `h`의 타입을 고친다. 정리의 왼쪽에 맞는 `transpose (transpose S)`를 오른쪽 `S`로 바꾼다. `exact h`는 그렇게 얻은 유도의 타입이 목표와 같음을 확인하고 증명을 끝낸다.

실패 유도의 가운데에는 `addMismatch`를 놓는다. 행 수가 이미 $`3`과 $`2`로 다르기 때문에 행과 열이 모두 같은 경우를 가정하면 첫 등식부터 성립할 수 없다. `fun h => …`로 그 가정을 받고, `cases h.1`로 자연수 등식에서 가능한 생성자가 없음을 확인한다. 이어 `transError` 두 개를 붙이면 결과의 오류는 한 번도 바뀌지 않는다.

```lean
def dDB : EvalError := .shapeMismatch (3, 1) (2, 3)

theorem sum_error : Evaluates ρD sumExpr (.error dDB) :=
  .addMismatch (.var "x") (.lit B) (fun h => by cases h.1)

theorem example_error : Evaluates ρD bigE (.error dDB) :=
  .transError (.transError sum_error)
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

특정한 두 입력에서는 유도와 계산이 같은 답을 냈다. 손으로 그린 나무와 평가기가 모든 식에서 일치하는지는 이제 일반 정리로 보인다.

# 규칙과 계산의 대응
%%%
tag := "ch02-s6"
%%%

실패하는 $`E`를 두고 누군가 전치가 오류 속의 모양도 뒤집는다고 주장했다고 하자. 그 주장을 받아들이면 함수의 결과가 같아도 평가 규칙의 결론이 달라질 수 있다. 반대로 열이 다를 때 쓸 오류 규칙을 빠뜨렸다면 함수가 오류를 내는 어떤 식에 대해서는 유도를 만들 수 없다. 유도에서 계산으로 갈 수 있는지, 계산에서 유도로 돌아갈 수 있는지를 각각 보아야 한다.

*정리 2.2 (규칙과 계산의 대응).* 모든 환경 $`ρ`, 식 $`e`, 결과 $`R`에 대해 $`ρ⊢e⇓R`일 필요충분조건은 $`\mathrm{eval}\ ρ\ e=R`이다.

## 유도에서 계산으로
%%%
tag := "ch02-s6-derivation-to-eval"
%%%

유도가 이미 주어졌으니 그 유도의 마지막 규칙을 본다. 규칙 위의 더 작은 유도에는 정리의 이 방향을 적용할 수 있다고 가정한다. 각 전제의 계산 결과를 알게 되면 바깥 식에 해당하는 `eval` 등식을 펼친다. 식에 대한 귀납을 하면 전치와 덧셈의 가지에서 다시 마지막 규칙을 찾아야 하지만, 유도에 귀납하면 어떤 성공이나 실패가 전제로 주어졌는지가 처음부터 드러난다.

*경우 Lit.* 유도는 $`ρ⊢⟨m⟩⇓\mathrm{ok}(m)`이다. `eval_lit`이 리터럴에 대하여 바로 그 결과를 준다. 전제 유도가 없으므로 이 경우에는 귀납가정이 없다.

*경우 Var.* 유도의 결과는 $`\mathrm{ok}(ρ(x))`이다. `eval_var`에서 같은 환경의 같은 이름을 읽어 그 값을 성공으로 감싼다. 환경에 값이 없어서 멈추는 경우는 정의 1.1의 환경에서는 생기지 않는다.

*경우 T-ok.* 전제의 유도에서 $`\mathrm{eval}\ ρ\ e=\mathrm{ok}(m)`이라는 귀납가정을 얻는다. 전치의 계산식에서 자식 계산을 이 등식의 오른쪽으로 바꾸면 `bind`가 $`m`을 전치하는 함수를 부른다. 결과 $`\mathrm{ok}(τ(m))`는 마지막 규칙의 결론과 같다.

*경우 T-err.* 이번에는 귀납가정이 $`\mathrm{eval}\ ρ\ e=\mathrm{error}(d)`이다. 전치의 계산식은 그 오류에서 끝나므로 행렬을 전치하는 함수를 부르지 않는다. 결론에 필요한 것은 새로운 오류가 아니라 전제와 똑같은 $`\mathrm{error}(d)`이다.

*경우 L-err.* 주어진 더 작은 유도는 왼쪽 $`l`의 실패 하나다. 귀납가정으로 $`\mathrm{eval}\ ρ\ l=\mathrm{error}(d)`를 안다. 덧셈 등식의 첫 `bind`에서 이 오류가 전체 결과가 된다. 오른쪽 계산을 시작하지 않으므로 오른쪽 귀납가정도 필요하지 않다.

*경우 R-err.* 왼쪽 유도의 귀납가정은 $`\mathrm{ok}(a)`라 하고, 오른쪽 유도의 귀납가정은 $`\mathrm{error}(d)`라 한다. 첫 `bind`가 $`a`를 건네므로 오른쪽까지 갈 수 있다. 두 번째 `bind`는 $`d`에서 끝난다. $`\mathrm{addMatrices}`를 부를 두 번째 값은 얻지 않는다.

*경우 A-ok.* 두 귀납가정으로 왼쪽은 $`a`, 오른쪽은 $`b`를 낸다는 계산 등식을 얻는다. 두 `bind`의 성공 갈래를 지나면 남은 계산은 $`\mathrm{addMatrices}\ a\ b`이다. 마지막 규칙에서 받은 두 축의 등식을 `addMatrices_ok`에 넣어 $`\mathrm{ok}(\mathrm{sum}(a,b))`를 얻는다.

*경우 A-dim.* 여기서도 두 귀납가정으로 두 행렬을 얻어 계산이 $`\mathrm{addMatrices}\ a\ b`에 닿는다. 마지막 규칙의 조건에 따라 두 축의 등식이 동시에 성립하지 않는다. 행이 다르면 첫 검사에서 실패한다. 행이 같다면 열이 달라야 하므로 둘째 검사에서 실패한다. `addMatrices_mismatch`는 두 경우 모두 같은 순서의 모양 쌍을 기록한다. 따라서 함수의 오류는 유도의 오류와 같다.

Lean에서 `induction h with`의 `h`가 식이 아니라 유도임에 유의한다. 마지막에 사용한 생성자에 따라 여덟 가지 목표가 생기고, 각 전제 유도에 대해 계산 등식이 귀납가정으로 주어진다. 다음 증명에서 `addLeftError` 가지에는 `ih` 하나만 있고, `addRightError`부터 `ihL`과 `ihR` 두 개가 보인다.

```lean
theorem Evaluates.toEval {ρ : Env} {e : Expr} {R : Result} (h : Evaluates ρ e R) :
    eval ρ e = R := by
  induction h with
  | lit m => exact eval_lit ρ m
  | var x => exact eval_var ρ x
  | transOk _ ih =>
    rw [eval_trans, ih]
    rfl
  | transError _ ih =>
    rw [eval_trans, ih]
    rfl
  | addLeftError _ _ ih =>
    rw [eval_add, ih]
    rfl
  | addRightError _ _ ihL ihR =>
    rw [eval_add, ihL]
    simp only [Except.bind, ihR]
  | addOk _ _ hr hc ihL ihR =>
    rw [eval_add, ihL]
    simp only [Except.bind, ihR]
    exact addMatrices_ok _ _ hr hc
  | addMismatch _ _ hne ihL ihR =>
    rw [eval_add, ihL]
    simp only [Except.bind, ihR]
    exact addMatrices_mismatch _ _ hne
```

`rw`는 현재 식의 뿌리에 해당하는 계산식을 펼치고 귀납가정으로 앞 결과를 고친다. 왼쪽 오류 가지의 마지막 `rfl`은 오류에서 `bind`가 끝난 계산을 확인한다. 오른쪽까지 도달한 가지에서는 `simp only [Except.bind, ihR]`로 두 번째 계산을 고친다. 그 계산이 성공한 마지막 두 가지에는 모양 검사 등식만 남는다. 3장에서도 주어진 유도의 마지막 규칙부터 나누고 전제마다 귀납가정을 얻는 방식을 쓴다.

## 계산에서 유도로
%%%
tag := "ch02-s6-eval-to-derivation"
%%%

이번에는 손에 든 유도가 없다. 먼저 임의의 식 $`e`에 대하여 $`ρ⊢e⇓\mathrm{eval}\ ρ\ e`를 세운다. 출발점이 식이므로 식의 네 생성자에 대해 구조적 귀납을 한다. 자식에는 그 자식의 계산 결과를 내는 유도가 있다고 가정한다. 어느 결과인지는 실제 평가 등식을 본 뒤에 알 수 있다.

*경우 리터럴.* 결과는 $`\mathrm{ok}(m)`으로 계산된다. _Lit_이 곧 필요한 유도다.

*경우 변수.* 결과는 $`\mathrm{ok}(ρ(x))`으로 계산된다. _Var_로 유도를 세운다.

*경우 전치.* 자식 $`e`의 계산이 $`\mathrm{ok}(m)`이면, 귀납가정의 결론에서 계산 결과를 이 성공으로 바꾸어 $`ρ⊢e⇓\mathrm{ok}(m)`을 얻는다. _T-ok_를 붙이면 함수가 준 전치 행렬의 유도가 된다. 자식 계산이 $`\mathrm{error}(d)`이면, 귀납가정으로 그 실패의 유도를 얻고 _T-err_를 붙인다. 어느 갈래이든 부모 계산과 결론이 맞는다.

*경우 덧셈.* 왼쪽 계산부터 나눈다. 실패하면 왼쪽 귀납가정을 그 실패에 맞춰 적고 _L-err_를 붙인다. 이 갈래에서는 오른쪽 귀납가정을 쓰지 않는다. 왼쪽이 $`\mathrm{ok}(a)`이면 그 성공 유도를 남겨 놓고 오른쪽 계산을 나눈다. 오른쪽이 실패하면 오른쪽 귀납가정으로 그 실패의 유도를 얻어 _R-err_를 붙인다. 오른쪽도 $`\mathrm{ok}(b)`이면 두 성공의 유도가 있으니 모양을 비교한다. 두 축이 같다면 함수는 좌표별 합을 내고 _A-ok_가 그 결과의 유도를 준다. 하나라도 다르면 함수는 왼쪽 모양과 오른쪽 모양의 쌍을 담은 오류를 내고 _A-dim_가 그 오류의 유도를 준다.

이제 가정으로 $`\mathrm{eval}\ ρ\ e=R`이 주어졌다면 방금 만든 유도의 마지막 결과를 그 등식으로 $`R`로 바꾼다. 목표는 여기서 $`ρ⊢e⇓R`이 된다. 귀납 도중에는 임의의 $`R`과 비교하며 움직일 필요 없이, 계산한 결과의 유도를 먼저 만드는 것으로 충분하다.

Lean에서는 `induction e with`가 네 식 생성자에 대한 가지를 만든다. `cases h : eval ρ e with`는 지금 계산할 결과가 성공인지 오류인지 나누고, 각 갈래에 원래 계산과 그 결과의 등식 `h`를 남긴다. 그래서 `rw [h] at ih`가 자식 유도의 결과를 갈래에 맞춰 고칠 수 있다. 덧셈의 `by_cases`에서는 두 축의 등식을 `∧`로 묶은 명제가 참인지 나눈다. 참이라는 증거의 `.1`은 행 등식, `.2`는 열 등식이다. 거짓이라는 증거를 받으면 두 축 중 하나 이상이 다르다는 `addMismatch`의 전제에 바로 쓴다.

```lean
theorem eval_has_derivation (ρ : Env) (e : Expr) : Evaluates ρ e (eval ρ e) := by
  induction e with
  | lit m => exact .lit m
  | var x => exact .var x
  | trans e ih =>
    rw [eval_trans]
    cases h : eval ρ e with
    | ok m =>
      rw [h] at ih
      exact .transOk ih
    | error d =>
      rw [h] at ih
      exact .transError ih
  | add l r ihL ihR =>
    rw [eval_add]
    cases hl : eval ρ l with
    | error d =>
      rw [hl] at ihL
      exact .addLeftError r ihL
    | ok a =>
      rw [hl] at ihL
      simp only [Except.bind]
      cases hr : eval ρ r with
      | error d =>
        rw [hr] at ihR
        exact .addRightError ihL ihR
      | ok b =>
        rw [hr] at ihR
        simp only []
        by_cases h : a.rows = b.rows ∧ a.cols = b.cols
        · rw [addMatrices_ok a b h.1 h.2]
          exact .addOk ihL ihR h.1 h.2
        · rw [addMatrices_mismatch a b h]
          exact .addMismatch ihL ihR h
```

두 방향을 `↔`의 양쪽 증명으로 묶는다. 오른쪽 증명 `fun h => …`가 받는 `h`는 계산 결과의 등식이다. `h ▸ …`는 등식의 왼쪽으로 쓰여 있던 유도 결과를 오른쪽으로 바꾼다. 정리 2.2의 “모든 환경, 식, 결과에 대해”를 Lean에서 `∀ ρ e R, Evaluates ρ e R ↔ eval ρ e = R`로 적을 수 있다. 아래 정리에서는 `ρ`, `e`, `R`을 정리 이름 뒤에 인자로 적었다.

```lean
theorem evaluates_iff {ρ : Env} {e : Expr} {R : Result} :
    Evaluates ρ e R ↔ eval ρ e = R := by
  exact ⟨Evaluates.toEval, fun h => h ▸ eval_has_derivation ρ e⟩
```

:::disclosure
Lean 4 형식화 · `Chapter02.evaluates_iff`

동반 모듈 `ToyJaxBook.Core.Ch02`는 `Evaluates`와 `eval`의 대응을 `evaluates_iff`로 증명한다. [전체 증명 보기](lean/Ch02.html#evaluates_iff).
:::

## 따름 결과 두 개
%%%
tag := "ch02-s6-corollaries"
%%%

*결정성.* 같은 $`ρ,e`에 대해 $`ρ⊢e⇓R_1`과 $`ρ⊢e⇓R_2`를 모두 세웠다면 두 유도에 정리의 정방향을 적용한다. 첫 등식을 뒤집고 둘째 등식과 이으면 $`R_1=\mathrm{eval}\ ρ\ e=R_2`이다. 결과가 성공이면 행렬의 두 축과 모든 원소가 같아야 하고, 오류이면 두 모양이 순서까지 같아야 한다. 결정성이 말하는 것은 결과의 유일성이다.

*전체성.* 임의의 $`ρ,e`에 대해 결과를 하나 고를 수 있다. $`R`을 $`\mathrm{eval}\ ρ\ e`로 잡으면 위의 두 번째 증명에서 바로 그 결과의 유도를 만들었다. 이 선택은 $`R`을 행렬 성공으로 한정하지 않는다. 실패하는 $`E`에도 전체성이 적용되며, 그 환경에서 유도를 가진 결과는 모양 오류다.

```lean
theorem evaluates_deterministic {ρ : Env} {e : Expr} {R₁ R₂ : Result}
    (h₁ : Evaluates ρ e R₁) (h₂ : Evaluates ρ e R₂) : R₁ = R₂ :=
  h₁.toEval.symm.trans h₂.toEval

theorem evaluates_total (ρ : Env) (e : Expr) : ∃ R, Evaluates ρ e R :=
  ⟨eval ρ e, eval_has_derivation ρ e⟩
```

`.symm`은 첫 계산 등식을 뒤집고 `.trans`는 가운데 식이 같은 두 등식을 잇는다. 전체성의 `∃ R, …`는 어떤 $`R`이 있어서 유도가 있다는 말이다. 1장에서는 `⟨…, …⟩` 표기에 행렬 구조체의 필드를 넣었다. 여기서는 목표가 존재 명제라서 먼저 결과 `eval ρ e`를, 이어 그 결과의 유도를 넣어 존재의 증거를 만든다. 가령 앞 절의 `example_error`를 정방향에 넣으면 같은 환경의 $`E`에 대한 모든 유도가 그 오류를 결과로 낸다는 것을 알 수 있다.

# 1장의 식은 그대로인가
%%%
tag := "ch02-s7"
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

*정리 2.3 (이전 식의 값).* 모든 환경 $`ρ`와 1장의 식 $`u∈L_1`에 대해 $`\mathrm{eval}\ ρ\ (ι(u))=\mathrm{ok}(v_ρ(u))`이다.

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

따라서 $`ρ_A`의 $`T(T(x))`에 정리 2.3과 정리 1.3을 차례로 쓰면 $`\mathrm{ok}(A)`를 얻는다. $`T(T(x+⟨B⟩))`은 새 덧셈이 들어 있으므로 그 방식으로 `eval`의 결과를 추론할 수 없다. 그 식에는 §2.4의 성공·실패 유도가 필요하다.

# 유도에서 읽을 수 있는 것
%%%
tag := "ch02-s8"
%%%

가령 전치 식의 결과가 $`\mathrm{error}(d)`라고 하자. 왜 오류 속의 모양이 그 상태로 남았는지 확인하려면 유도의 맨 아래 규칙을 거꾸로 읽는다. 결론의 식이 전치이므로 끝 규칙은 _T-ok_나 _T-err_다. 결론이 실패이므로 _T-ok_도 배제된다. 남은 _T-err_의 전제를 읽으면 자식이 같은 $`\mathrm{error}(d)`를 냈다는 유도를 꺼낼 수 있다. $`E`에서는 두 번 이 방법을 쓰면 안쪽 덧셈의 오류 유도에 닿는다.

```lean
theorem trans_error_inv {ρ : Env} {e : Expr} {d : Chapter02.EvalError}
    (h : Evaluates ρ (.trans e) (.error d)) : Evaluates ρ e (.error d) := by
  cases h with
  | transError hChild => exact hChild
```

`cases h with`는 `h`를 만든 마지막 생성자로 경우를 나눈다. 유도의 타입에 이미 `.trans e`와 `.error d`가 적혀 있어서, 그 모양과 맞지 않는 생성자는 가지에 나타나지 않는다. 이런 증명을 _역전_이라 한다. §2.6의 귀납은 전제 유도에 일반 정리를 되풀이해 적용했고, 여기의 역전은 마지막 규칙에서 전제 하나를 꺼내는 것으로 충분하다.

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

오른쪽 우선 규칙도 결정적이고 전체적이다. 정리 2.2의 증명에서 덧셈의 오류 가지를 오른쪽부터 살피도록 고치면 대응을 보일 수 있다. 두 값이 나온 뒤의 모양 검사와 나머지 식의 증명은 그대로 쓴다. 오른쪽 우선 규칙의 대응 증명은 연습으로 남긴다. 3장의 의미 동치와 5장의 정확성 정리는 이 장에서 정한 왼쪽 우선의 결과를 기준으로 삼는다.

5장의 후보 `rightFirst`에도 같은 식을 주면 오른쪽 합 $`T(x)+y`부터 번역한다. 그 안에서도 오른쪽의 $`y`를 먼저 쌓고 다음에 $`T(x)`를 쌓으므로 첫 덧셈 직전의 스택은 위에서부터 $`τ(A),D` 순이다. 기계의 `add`는 맨 위를 오른쪽 값, 그 아래를 왼쪽 값으로 읽어 $`D`와 $`τ(A)`를 그 순서로 넘긴다. 그래서 이 후보의 오류는 $`(3×1,3×2)`다. `evalRight`는 오른쪽 $`y`를 먼저 평가한 뒤에도 `addMatrices a b`로 $`τ(A)`를 왼쪽에 두므로 $`(3×2,3×1)`을 낸다.

[C02-SWAP](chapter-02/index.html#C02-SWAP)의 $`E`를 $`ρ_D`에서 다시 보자. `evalRight`는 안쪽 덧셈의 리터럴 $`⟨B⟩`을 먼저 읽고 $`x`를 나중에 읽는다. 두 잎이 모두 성공하고 `addMatrices`에 $`D,B`를 그 순서로 넘기므로, `evalRight`의 오류 쌍은 $`(3×1,2×3)`이다. 왼쪽 우선의 `eval`도 같은 오류를 낸다. 평가 순서만 바꾼 효과는 위의 식처럼 두 자식이 서로 다른 오류를 낼 때 드러난다.

같은 $`E`를 `rightFirst`로 번역하면 $`B`를 먼저 스택에 쌓고 그 위에 $`D`를 쌓는다. `add`가 위에서 집은 $`D`를 오른쪽 값으로 쓰므로, `rightFirst`의 오류 쌍은 $`(2×3,3×1)`이다. 이어지는 전치 명령에 도달하기 전에 실행이 끝난다. 이 오류는 덧셈 하나만으로도 피연산자 순서가 바뀌었음을 보여 준다.

한 자식이 실패한 뒤 다른 쪽의 결과까지 관찰하려면 평가 도중의 상태를 드러내는 정의가 필요하다. 4장의 명령 하나 실행에서는 다음 명령으로 넘어가기 전의 상태를 스택으로 기록한다.

# 이 장에서 새로 소개한 Lean 구성 요소
%%%
tag := "ch02-s9"
%%%

:::table +header
*
  * 종류
  * 이름
  * 이 장에서 하는 일
*
  * 선언
  * 귀납 술어의 `inductive`
  * 전제 유도에서 결론 유도를 만드는 생성자를 규칙마다 하나씩 둔다.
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
  * 논리
  * `∀`, `↔`, `▸`
  * 모든 식의 대응을 두 방향으로 적고, 등식으로 이미 얻은 유도의 결과를 바꿔 쓴다.
*
  * 논리
  * 논리곱 `∧`와 투영 `.1`·`.2`
  * 두 축의 등식을 함께 표현하고 그 증거에서 행과 열의 등식을 각각 꺼낸다.
*
  * 논리
  * `∃`와 존재 증거 `⟨…, …⟩`
  * 어떤 결과가 존재함을 보이기 위해 그 결과와 유도를 준다. 1장의 같은 괄호 표기에는 행렬 구조체의 필드를 넣었다.
*
  * 등식
  * `.symm`·`.trans`
  * 한 등식을 뒤집고, 가운데 식이 같은 두 등식을 잇는다.
*
  * 전술
  * `induction … with`, 유도에 대한 `cases … with`
  * 유도나 식에 귀납하고 유도의 마지막 규칙에서 전제를 꺼낸다.
*
  * 전술
  * `cases h : … with`, `by_cases`
  * 계산 결과에 따라 나누면서 그 갈래의 등식을 `h`로 남기거나, 명제가 참인지에 따라 나눈다.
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

## C02-TRACE · 다른 실패 유도 읽기
%%%
tag := "C02-TRACE"
%%%

`practiceTree`는 $`T(x+y)`다. 성공 환경에서는 두 이름에 모두 `A`를 준다. 안쪽 합의 원소와 모양을 먼저 적고, 전치를 수행한 뒤의 원소 목록을 `traceOkAnswer`에 적는다. 실패 환경에서는 $`x`에 `D`, $`y`에 `A`를 준다. 두 잎에서 시작해 `trace_failure`의 유도 나무를 그린다. 그다음 그 유도에서 오류가 생기는 가로줄과 오류가 전달되는 가로줄을 하나씩 표시한다.

Lean에서는 `traceOkAnswer`를 채우고 `trace_ok`와 `trace_failure`를 증명한다.

```
cp -n exercises/02/C02-TRACE.lean MyC02Trace.lean
python3 check_exercise.py C02-TRACE MyC02Trace.lean
```

[풀이](chapter-02/index.html#sol-C02-TRACE)

:::disclosure
힌트 · 유도는 아래에서 위로 적는다

`trace_failure`의 목표는 전치 식의 실패다. 어느 생성자가 그런 결론을 만드는가? 그 생성자의 전제에는 어느 덧셈 규칙의 결론이 필요한가? §2.5의 `example_error`가 같은 모양의 유도다.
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

[1장 과제](chapter-01/index.html#ch01-homework)에서 정한 `scaleMatrix a m`은 모양을 그대로 두고 각 원소에 정수 `a`를 곱한다. 이번에는 덧셈과 스칼라곱을 함께 쓸 수 있는 언어를 평가한다. 과제는 모두 아래의 공용 정의를 쓴다. 새로 더한 것은 `SExpr`의 마지막 생성자 `scale`, `seval`의 마지막 계산식, `SEvaluates`의 두 새 규칙이다.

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

```lean
inductive SEvaluates (ρ : Env) : SExpr → Result → Prop where
  | lit (m : Matrix) : SEvaluates ρ (.lit m) (.ok m)
  | var (x : String) : SEvaluates ρ (.var x) (.ok (ρ x))
  | transOk {e : SExpr} {m : Matrix} :
      SEvaluates ρ e (.ok m) → SEvaluates ρ (.trans e) (.ok (transpose m))
  | transError {e : SExpr} {d : EvalError} :
      SEvaluates ρ e (.error d) → SEvaluates ρ (.trans e) (.error d)
  | addLeftError {l : SExpr} (r : SExpr) {d : EvalError} :
      SEvaluates ρ l (.error d) → SEvaluates ρ (.add l r) (.error d)
  | addRightError {l r : SExpr} {a : Matrix} {d : EvalError} :
      SEvaluates ρ l (.ok a) → SEvaluates ρ r (.error d) →
      SEvaluates ρ (.add l r) (.error d)
  | addOk {l r : SExpr} {a b : Matrix} :
      SEvaluates ρ l (.ok a) → SEvaluates ρ r (.ok b) →
      (hr : a.rows = b.rows) → (hc : a.cols = b.cols) →
      SEvaluates ρ (.add l r) (.ok (sumMatrix a b hr hc))
  | addMismatch {l r : SExpr} {a b : Matrix} :
      SEvaluates ρ l (.ok a) → SEvaluates ρ r (.ok b) →
      ¬ (a.rows = b.rows ∧ a.cols = b.cols) →
      SEvaluates ρ (.add l r) (.error (.shapeMismatch (shape a) (shape b)))
  | scaleOk (a : Int) {e : SExpr} {m : Matrix} :
      SEvaluates ρ e (.ok m) → SEvaluates ρ (.scale a e) (.ok (scaleMatrix a m))
  | scaleError (a : Int) {e : SExpr} {d : EvalError} :
      SEvaluates ρ e (.error d) → SEvaluates ρ (.scale a e) (.error d)
```

## C02-BRANCH · 정리 2.2에 가지 더하기
%%%
tag := "C02-BRANCH"
%%%

먼저 규칙을 두 줄로 적는다. 자식이 성공하는 경우와 실패하는 경우를 나누어 종이에 추론 규칙을 적고, 그 아래에 계산식 하나를 `do`로 적는다. 그다음 `scaleOk`, `scaleError`, `seval_scale`과 대조한다. 배율 0을 주어도 자식의 유도를 요구하는지 확인한다.

두 방향의 이전 가지는 주어진다. 앞 방향에서 새 규칙마다 전제 유도로부터 얻은 귀납가정이 무엇인지 쓴 뒤, 그 등식으로 `seval_scale`을 계산한다. 뒤 방향에서는 자식의 계산 결과에 따라 두 가지로 나누고 자식의 귀납가정을 갈래에 맞게 고친다. Lean에서는 `sorry` 세 개를 채운다.

```
cp -n exercises/02/C02-BRANCH.lean MyC02Branch.lean
python3 check_exercise.py C02-BRANCH MyC02Branch.lean
```

[풀이](chapter-02/index.html#sol-C02-BRANCH)

:::disclosure
힌트 · 전치 가지를 본뜬다

스칼라곱도 자식 하나를 받아 성공한 행렬만 바꾼다. 두 방향 모두 전치 가지에서 `seval_trans`를 `seval_scale`로, 전치 규칙을 스칼라곱 규칙으로 바꾸면 된다. 스칼라곱 규칙은 배율 `a`를 명시적인 인자로 받는다.
:::

## C02-ZERO · 0을 곱하기 전에
%%%
tag := "C02-ZERO"
%%%

$`0·(x+⟨B⟩)`는 $`ρ_A`에서 2×3 영행렬을 낸다. 어떤 환경에서도 같은 2×3 영행렬을 돌려주도록 바꾸는 후보를 생각해 보라. $`ρ_D`가 그 후보를 반박하는 이유를 규칙의 이름과 함께 설명한다.

Lean에서는 $`ρ_A`의 성공과 그 원소, $`ρ_D`의 실패 유도, 그리고 상수 영행렬과 다른 결과를 차례로 증명한다.

```
cp -n exercises/02/C02-ZERO.lean MyC02Zero.lean
python3 check_exercise.py C02-ZERO MyC02Zero.lean
```

[풀이](chapter-02/index.html#sol-C02-ZERO)

:::disclosure
힌트 · 배율보다 자식이 먼저다

`zero_error`의 마지막 규칙은 배율을 보지 않는다. 자식 덧셈의 유도는 §2.5의 `sum_error`와 같은 방법으로 세운다. `zero_const_differs`에서는 두 결과가 같다는 가정을 받아 `cases`로 나누어 본다.
:::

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

## C02-TRACE
%%%
tag := "sol-C02-TRACE"
%%%

성공 환경에서 합의 두 행은 $`[−4,−2,0]`, $`[2,4,6]`이고, 전치하면 $`3×2` 행렬 $`[[−4,2],[−2,4],[0,6]]`가 된다. 실패 환경을 $`ρ`라 하면 $`ρ(x)`와 $`ρ(y)`를 읽는 두 _Var_는 성공한다. _A-dim_(`addMismatch`)이 오류를 만들고 _T-err_(`transError`)는 그 쌍을 그대로 전달한다.

$$`\dfrac{\dfrac{\dfrac{}{ρ⊢x⇓\mathrm{ok}(D)}\;\textsf{Var}\quad \dfrac{}{ρ⊢y⇓\mathrm{ok}(A)}\;\textsf{Var}\quad 3×1≠2×3}{ρ⊢x+y⇓\mathrm{error}(\mathrm{mismatch}(3×1,2×3))}\;\textsf{A-dim}}{ρ⊢T(x+y)⇓\mathrm{error}(\mathrm{mismatch}(3×1,2×3))}\;\textsf{T-err}`

```lean -keep
def practiceTree : Expr := .trans (.add (.var "x") (.var "y"))

def traceOkAnswer : Observation := .ok ((3, 2), [[-4, 2], [-2, 4], [0, 6]])

theorem trace_ok :
    observe (inputs A A) practiceTree = traceOkAnswer := rfl

theorem trace_failure :
    Evaluates (inputs D A) practiceTree (.error (.shapeMismatch (3, 1) (2, 3))) :=
  .transError (.addMismatch (.var "x") (.var "y") (fun h => by cases h.1))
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

## C02-BRANCH
%%%
tag := "sol-C02-BRANCH"
%%%

두 규칙은 다음과 같다. 성공 규칙은 자식의 $`\mathrm{ok}(m)` 유도를 받아 $`\mathrm{ok}(a·m)`을 낸다. 실패 규칙은 자식의 $`\mathrm{error}(d)` 유도를 받아 같은 $`\mathrm{error}(d)`를 낸다. 계산식은 `do`에서 자식의 행렬 `m`을 받은 다음 줄에 `return scaleMatrix a m`을 쓴다. 배율이 0이어도 두 규칙 모두 자식의 유도를 전제로 요구한다.

$$`\dfrac{ρ⊢e⇓\mathrm{ok}(m)}{ρ⊢a·e⇓\mathrm{ok}(a·m)}\;\textsf{S-ok}\qquad \dfrac{ρ⊢e⇓\mathrm{error}(d)}{ρ⊢a·e⇓\mathrm{error}(d)}\;\textsf{S-err}`

앞 방향에서는 귀납가정이 자식 계산을 성공이나 오류의 등식으로 고친다. 거꾸로는 그 계산의 결과부터 보고 어느 규칙을 쓸지 고른다.

```lean -keep
theorem seval_trans (ρ : Env) (e : SExpr) :
    seval ρ (.trans e) = (seval ρ e).bind (fun m => .ok (transpose m)) := rfl

theorem seval_add (ρ : Env) (l r : SExpr) :
    seval ρ (.add l r) =
      (seval ρ l).bind fun a => (seval ρ r).bind fun b => addMatrices a b := rfl

theorem SEvaluates.toSeval {ρ : Env} {e : SExpr} {R : Result} (h : SEvaluates ρ e R) :
    seval ρ e = R := by
  induction h with
  | lit m => exact rfl
  | var x => exact rfl
  | transOk _ ih =>
    rw [seval_trans, ih]
    rfl
  | transError _ ih =>
    rw [seval_trans, ih]
    rfl
  | addLeftError _ _ ih =>
    rw [seval_add, ih]
    rfl
  | addRightError _ _ ihL ihR =>
    rw [seval_add, ihL]
    simp only [Except.bind, ihR]
  | addOk _ _ hr hc ihL ihR =>
    rw [seval_add, ihL]
    simp only [Except.bind, ihR]
    exact addMatrices_ok _ _ hr hc
  | addMismatch _ _ hne ihL ihR =>
    rw [seval_add, ihL]
    simp only [Except.bind, ihR]
    exact addMatrices_mismatch _ _ hne
  | scaleOk a _ ih =>
    rw [seval_scale, ih]
    rfl
  | scaleError a _ ih =>
    rw [seval_scale, ih]
    rfl

theorem seval_has_derivation (ρ : Env) (e : SExpr) : SEvaluates ρ e (seval ρ e) := by
  induction e with
  | lit m => exact .lit m
  | var x => exact .var x
  | trans e ih =>
    rw [seval_trans]
    cases h : seval ρ e with
    | ok m =>
      rw [h] at ih
      exact .transOk ih
    | error d =>
      rw [h] at ih
      exact .transError ih
  | add l r ihL ihR =>
    rw [seval_add]
    cases hl : seval ρ l with
    | error d =>
      rw [hl] at ihL
      exact .addLeftError r ihL
    | ok a =>
      rw [hl] at ihL
      simp only [Except.bind]
      cases hr : seval ρ r with
      | error d =>
        rw [hr] at ihR
        exact .addRightError ihL ihR
      | ok b =>
        rw [hr] at ihR
        simp only []
        by_cases h : a.rows = b.rows ∧ a.cols = b.cols
        · rw [addMatrices_ok a b h.1 h.2]
          exact .addOk ihL ihR h.1 h.2
        · rw [addMatrices_mismatch a b h]
          exact .addMismatch ihL ihR h
  | scale a e ih =>
    rw [seval_scale]
    cases h : seval ρ e with
    | ok m =>
      rw [h] at ih
      exact .scaleOk a ih
    | error d =>
      rw [h] at ih
      exact .scaleError a ih

theorem sevaluates_iff {ρ : Env} {e : SExpr} {R : Result} :
    SEvaluates ρ e R ↔ seval ρ e = R :=
  ⟨SEvaluates.toSeval, fun h => h ▸ seval_has_derivation ρ e⟩
```

## C02-ZERO
%%%
tag := "sol-C02-ZERO"
%%%

그 후보는 $`ρ_D`에서 틀린다. 자식 덧셈에서 _A-dim_(`addMismatch`)이 먼저 오류를 낸다. 스칼라곱의 실패 규칙(`scaleError`)이 그 오류를 전달하므로 성공은 나올 수 없다. 배율 0도 이 규칙이 받는 배율 가운데 하나다. [C02-BRANCH](chapter-02/index.html#C02-BRANCH)의 대응에 따라 $`ρ_D`에서 이 식의 결과는 그 오류 하나뿐이다.

```lean -keep
def zeroTimesSum : SExpr := .scale 0 (.add (.var "x") (.lit B))
def Z23 : Matrix := ⟨2, 3, fun _ _ => 0⟩

theorem zero_ok : seval ρA zeroTimesSum = .ok (scaleMatrix 0 S) := rfl

theorem zero_entries : view (scaleMatrix 0 S) = view Z23 := rfl

theorem zero_error : SEvaluates ρD zeroTimesSum (.error dDB) :=
  .scaleError 0 (.addMismatch (.var "x") (.lit B) (fun h => by cases h.1))

theorem zero_const_differs : seval ρD zeroTimesSum ≠ seval ρD (.lit Z23) := by
  intro h
  cases h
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
