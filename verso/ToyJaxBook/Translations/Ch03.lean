-- English SHA-256: 24f7435d4cb5655c9e4700e0644322cc0698adf8227961409c4a098be7b681fb
-- Terminology SHA-256: 2378f2c23fc18ad151f70cb789cc19d2bf77be3d29b3b79bd4a2ae9b0169b484
import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Translations.Ch02

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "최적화와 의미 동치" =>
%%%
tag := "ch03"
file := "chapter-03"
%%%

:::chapterGuide
*이 장에서.* 값과 첫 오류에 대한 의미 동치를 정의하고, 쌍 제거 재작성 규칙의 건전성을 보인 뒤 한 번의 순회로 동작하는 최적화기 `opt`가 의미를 보존하고 인접한 쌍을 모두 없앰을 검증한다.

*선수 지식.* 2장의 평가 규칙, `eval`, 그리고 식에 대한 구조적 귀납.

*이어지는 내용.* 4장은 컴파일러의 목적지가 되는 스택 기계와 명령열을 도입한다.
:::

*Lean 4* · [ToyJaxBook.Core.Ch03](lean/Ch03.html) (재작성과 최적화기) · [전체 Lean 소스](lean/index.html)

2장에서 계산한 식 $`E=T(T(x+⟨B⟩))`를 다시 보자. $`x`에 행렬 $`A`를 넣으면 $`E`는 합 $`S=A+B`를 두 번 뒤집어 $`S`를 돌려준다. $`x`에 $`D`를 넣으면 안쪽 덧셈이 모양이 맞지 않아 실패하고, 그 오류가 두 전치를 그대로 지나 나온다. 바깥의 $`T` 두 개를 지운 $`x+⟨B⟩`는 두 입력에서 똑같이 행동한다. 그러면 컴파일러는 입력을 보기 전에 $`E`를 $`x+⟨B⟩`로 바꿔도 될까? 일반적으로 $`T(T(e))`를 $`e`로 지워도 될까? 값이 같다는 것만으로는 부족하다. 덧셈이 실패하는 입력에서는 같은 오류까지 나와야 하고, 지우는 자리가 더 큰 덧셈 속에 들어 있어도 같은 말이 성립해야 한다.

1·2장의 평가가 이상화된 인터프리터라면, 이 질문에 답하는 재작성 규칙은 이상화된 최적화기다. 인터프리터는 식 하나와 입력 하나를 받아 값이나 첫 오류를 돌려주고, 최적화기는 입력을 보기 전에 식의 모양을 고쳐 쓴다. 이 장을 덮을 때 독자는 어떤 변환에 대해 ‘의미가 보존되었는가’와 ‘이중 전치가 사라졌는가’를 서로 다른 증명으로 말할 수 있어야 한다. 구체적으로는 전치 쌍을 지우는 최적화기가 모든 환경에서 값과 첫 오류를 보존한다는 정리 3.6과, 그 출력에 이웃한 전치 쌍이 남지 않는다는 정리 3.8을 증명한다.

```lean -show
namespace Chapter03

open Chapter01 (Matrix shape transpose transpose_twice sample column view toRows)
open Chapter01 (scaleMatrix)
open Chapter02 (Expr Env eval inputs observe Observation EvalError SExpr seval)
```

# 앞 장에서 받는 것
%%%
tag := "ch03-prev"
number := false
%%%

질문을 계산으로 따라가려면 1·2장의 결과가 몇 가지 필요하다. 행렬 값 $`m`은 행의 수 $`r`, 열의 수 $`c`, 그리고 $`0≤i<r`, $`0≤j<c`인 모든 좌표에서 읽는 정수 $`m[i,j]`로 이루어진다. 모양은 $`r×c`로 쓴다. 전치 $`τ(m)`은 행과 열을 맞바꾼 값으로, 모양이 $`c×r`이고 $`τ(m)[i,j]=m[j,i]`다. 1장의 행렬 법칙은 $`τ(τ(m))=m`이다. 두 번 맞바꾸면 두 축이 제자리로 오고, 좌표 $`(i,j)`는 $`(j,i)`를 거쳐 다시 $`(i,j)`가 되기 때문이다. 이 장은 법칙을 Lean의 `transpose_twice`로 인용한다. 예제에 쓸 행렬은 1장의 $`A`와 $`D`, 2장에서 더한 $`B`, 그리고 $`A+B`인 $`S`다.

:::table +header
*
  * 이름
  * 모양
  * 행
*
  * $`A`
  * 2×3
  * \[−2, −1, 0\], \[1, 2, 3\]　(원소는 $`3i+j−2`)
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

식은 네 가지다. 리터럴 $`⟨m⟩`, 변수 $`x`, 전치 $`T(e)`, 덧셈 $`l+r`이다. 환경 $`ρ`는 모든 이름에 행렬 하나를 준다. 이 장에서는 두 환경만 쓴다. $`ρ_A`는 $`x`에 $`A`를, $`ρ_D`는 $`x`에 $`D`를 주고, 다른 이름 $`y`에는 두 환경 모두 $`D`를 준다. 이 책이 끝까지 쓰는 식이 $`E`다. Lean에서는 아래 조각이다.

```lean (name := matrices)
def A : Matrix := sample
def D : Matrix := column
def B : Matrix := ⟨2, 3, fun _ _ => 1⟩
```

```lean (name := envs)
def ρA : Env := inputs A D
def ρD : Env := inputs D D
```

```lean (name := sumExpr)
def sumExpr : Expr := .add (.var "x") (.lit B)
def bigE : Expr := .trans (.trans sumExpr)
```

```lean -show
example : Chapter03.A = Chapter02.A := rfl
example : Chapter03.B = Chapter02.B := rfl
example : Chapter03.D = Chapter02.D := rfl
example : Chapter03.ρA = Chapter02.ρA := rfl
example : Chapter03.ρD = Chapter02.ρD := rfl
example : Chapter03.sumExpr = Chapter02.sumExpr := rfl
example : Chapter03.bigE = Chapter02.bigE := rfl

#guard view A == ((2, 3), [[-2, -1, 0], [1, 2, 3]])
#guard view D == ((3, 1), [[2], [1], [0]])
#guard view B == ((2, 3), [[1, 1, 1], [1, 1, 1]])
#guard observe ρA sumExpr == .ok ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard observe ρA (.trans sumExpr) == .ok ((3, 2), [[-1, 2], [0, 3], [1, 4]])
#guard observe ρA bigE == .ok ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard observe ρD sumExpr == .error (.shapeMismatch (3, 1) (2, 3))
#guard observe ρD bigE == .error (.shapeMismatch (3, 1) (2, 3))
```

평가 결과는 $`\mathrm{ok}(m)` 또는 $`\mathrm{error}(\mathrm{mismatch}(p,q))`다. $`p`와 $`q`는 더하지 못한 두 피연산자의 모양이고, 왼쪽 모양이 앞에 온다. 2장은 평가를 규칙 여덟 개로 적고(정의 2.1) 그 규칙이 정당화하는 결과가 함수 `eval ρ e`의 결과와 같음을 증명했다(정리 2.2). 규칙 여덟 개는 리터럴 하나, 변수 하나, 전치 둘(자식이 성공할 때와 실패할 때), 덧셈 넷(왼쪽이 실패할 때, 왼쪽이 성공하고 오른쪽이 실패할 때, 두 축이 같아 성공할 때, 축이 달라 실패할 때)이다. 이 장은 함수의 네 등식을 쓴다. 증명은 모두 `rfl`이다. 정의를 펼치면 양변이 같은 항이기 때문이다.

```lean (name := eval_eqs)
theorem eval_lit (ρ : Env) (m : Matrix) : eval ρ (.lit m) = .ok m := rfl

theorem eval_var (ρ : Env) (x : String) : eval ρ (.var x) = .ok (ρ x) := rfl

theorem eval_trans (ρ : Env) (e : Expr) :
    eval ρ (.trans e) = (eval ρ e).map transpose := rfl

theorem eval_add (ρ : Env) (l r : Expr) :
    eval ρ (.add l r) =
      (eval ρ l).bind fun a => (eval ρ r).bind fun b => Chapter02.addMatrices a b := rfl
```

마지막 등식이 이 장 내내 쓰이는 사실이다. 덧셈은 왼쪽부터 계산한다. 왼쪽이 실패하면 오른쪽은 보지도 않고 그 오류로 끝난다. 왼쪽이 성공해야 오른쪽을 계산하고, 두 값 $`a`, $`b`가 나오면 `addMatrices`가 두 축의 길이를 비교한다. 행의 수와 열의 수가 모두 같을 때만 좌표마다 $`a[i,j]+b[i,j]`로 성공하고, 하나라도 다르면 $`\mathrm{mismatch}(\mathrm{shape}\ a,\ \mathrm{shape}\ b)`로 실패한다. 전치는 자식이 성공했을 때만 $`τ`를 적용하고(`Except.map`), 자식이 실패하면 그 오류를 그대로 돌려준다.

이제 $`E`를 두 환경에서 끝까지 계산하자. $`S`의 원소는 $`A[i,j]+B[i,j]`이므로 첫 행이 $`−2+1=−1`, $`−1+1=0`, $`0+1=1`이고 둘째 행이 $`1+1=2`, $`2+1=3`, $`3+1=4`다. $`ρ_D`에서는 왼쪽 $`D`가 3×1이고 오른쪽 $`B`가 2×3이어서 행의 수가 $`3≠2`다. 덧셈은 두 축이 같아야 성공하므로 $`\mathrm{mismatch}(3×1,\,2×3)`으로 실패하고, 두 전치는 이 오류를 그대로 전달한다.

:::table +header
*
  * 부분식
  * $`ρ_A`에서의 결과
  * $`ρ_D`에서의 결과
*
  * $`x`
  * $`\mathrm{ok}(A)`
  * $`\mathrm{ok}(D)`
*
  * $`⟨B⟩`
  * $`\mathrm{ok}(B)`
  * $`\mathrm{ok}(B)`
*
  * $`x+⟨B⟩`
  * $`\mathrm{ok}(S)`
  * $`\mathrm{error}(\mathrm{mismatch}(3×1,\,2×3))`
*
  * $`T(x+⟨B⟩)`
  * $`\mathrm{ok}(τ(S))`, 3×2
  * 같은 오류
*
  * $`E=T(T(x+⟨B⟩))`
  * $`\mathrm{ok}(τ(τ(S)))=\mathrm{ok}(S)`
  * 같은 오류
:::

표의 $`ρ_A` 열부터 읽자. $`ρ_A`에서 $`E`는 합 $`S`를 두 번 뒤집어 $`S`로 돌아온다. 바깥의 $`T` 두 개를 손가락으로 짚고 그 두 마디를 지운 나무 $`x+⟨B⟩`를 옆에 그려 보면, 이 환경에서는 두 나무의 값이 같다. 그러나 환경 하나에서 같다는 확인은 모든 환경에서 같다는 증명이 아니다. 입력이 정해지기 전에 이 변환을 해도 되는가? 이것이 이 장의 질문이다.

$`ρ_D` 열은 다른 종류의 시험이다. $`ρ_D`에서는 값이 나오지 않고, 안쪽 덧셈이 만든 오류 $`\mathrm{mismatch}(3×1,\,2×3)`이 두 전치를 지나 나온다. $`x+⟨B⟩`도 같은 오류를 낸다. 값이 나오는 입력만 비교했다면 이 환경은 시험에 들어가지도 못했을 것이다. 그러므로 ‘같다’의 정의는 두 식이 같은 오류를 내는 경우를 포함해야 하고, 오류의 어느 부분까지 같아야 하는지도 정해야 한다. §3.1이 이를 정한다.

고친 식을 더 큰 덧셈 속에 넣으면 질문이 하나 더 생긴다. $`⟨B⟩+T(T(x))`에서는 왼쪽 $`⟨B⟩`가 성공하니 오른쪽의 두 전치를 지워도 될 것 같다. 그러나 $`(⟨B⟩+⟨D⟩)+T(T(x))`에서는 왼쪽이 먼저 실패하고, 오른쪽은 결과에 아예 쓰이지 않는다. 이런 자리에서도 작은 식에서 얻은 등식을 쓸 수 있으려면 근거가 필요하다. §3.2의 규칙 네 개와 §3.3의 증명이 그 근거를 준다.

끝으로 아무것도 고치지 않는 변환을 생각해 보자. 이 변환은 원래 식을 그대로 돌려주므로 위의 모든 비교를 통과한다. 그래도 이중 전치를 지웠다고 할 수는 없다. 그렇다면 ‘지웠다’는 말은 어떤 조건으로 요구해야 할까? 이 장은 요구를 둘로 나눈다. 정리 3.6은 변환이 결과를 바꾸지 않는다고 말하고, 정리 3.8은 출력의 어느 자리에도 연속한 전치가 남아 있지 않다고 말한다. 항등 변환은 앞의 것만 만족한다.

# 같은 결과라는 말
%%%
tag := "ch03-s1"
%%%

도입에서 얻은 요구는 두 가지였다. 값이 나오면 같은 값이어야 하고, 오류가 나면 같은 오류여야 한다. $`u≈v`는 “어떤 입력을 넣어도 두 식이 같은 행렬을 내거나 같은 첫 오류로 멈춘다”로 읽는다. 정의는 이 문장을 그대로 식으로 쓴다. 입력마다 결과를 비교해 의미가 같다고 정의하는 방식은 자매 교재 「프로그래밍 언어」(PL) 1장의 더 읽을거리가 소개한 정의에 기댄다.

*정의 3.1 (의미 동치).* 두 식 $`u`, $`v`에 대해 $`u≈v`란 모든 환경 $`ρ`에서 $`\mathrm{eval}\ ρ\ u=\mathrm{eval}\ ρ\ v`라는 뜻이다. 결과가 행렬이면 두 축과 모든 원소가 같고, 오류이면 오류의 원인과 두 모양의 순서까지 같다.

두 식을 손으로 비교해 보자. $`x+⟨B⟩`와 $`⟨B⟩+x`는 피연산자의 순서만 다르니 같아 보인다. $`ρ_A`에서는 앞의 식이 좌표 $`(i,j)`마다 $`A[i,j]+1`을, 뒤의 식이 $`1+A[i,j]`를 내고, 정수의 덧셈은 교환법칙을 만족하므로 두 식 모두 $`S`다. $`ρ_D`에서는 앞의 식이 $`\mathrm{mismatch}(3×1,\,2×3)`으로, 뒤의 식이 $`\mathrm{mismatch}(2×3,\,3×1)`로 실패한다. 두 식이 모두 모양이 맞지 않아 실패하지만 정의 3.1은 두 모양의 순서까지 같기를 요구하므로 두 오류는 다르다. 따라서 $`x+⟨B⟩≈⟨B⟩+x`는 거짓이다. 이 거짓은 환경 $`ρ_D` 하나로 증명된다.

이 정의가 지나치게 엄격하다고 느낄 수 있다. 성공한 입력에서만 값을 비교하는 약한 관계도 정의할 수 있다. “두 식이 모두 성공하는 환경에서 값이 같다”로 정의하면 위의 두 식은 같아진다. 그런데 이 약한 관계에서는 모든 환경에서 실패하는 식, 예컨대 $`⟨B⟩+⟨D⟩`가 어떤 식과도 같아진다. 성공하는 환경이 하나도 없어 비교할 값이 없기 때문이다. 오류가 나야 할 프로그램을 계산에 성공하는 프로그램으로 바꾸는 최적화도 이 관계에서는 허용된다. 이 책이 처음에 던진 질문은 성공하면 같은 값을, 실패하면 같은 첫 오류를 요구한다. 그 요구와 같은 강도의 관계를 택하는 것이 자연스럽다. 이 엄격함이 어떤 결과를 부르는지는 §3.7의 네 진술이 보여 준다.

단순화를 하나 밝혀 둔다. 이 책의 환경은 모든 이름에 행렬을 하나씩 주므로 ‘정의되지 않은 변수’라는 실패는 없고, 평가의 오류는 덧셈의 모양 검사에서만 나온다. 실제 언어에는 이름을 찾지 못하는 오류도 있다. 그러나 오류의 종류가 하나 늘어도 이 장의 논증은 달라지지 않는다. 정의 3.1은 오류가 무엇이든 그 값 전체가 같기만 요구하기 때문이다.

Lean에서는 정의 3.1을 한 줄로 쓰고 코어의 `HasEquiv`에 연결한다. `≈`는 Lean 코어가 `HasEquiv` 클래스로 이미 제공하는 표기다. 새 중위 연산자를 따로 정의하면 코어의 표기와 겹쳐 모호성 오류가 나므로 `instance`로 잇는다. 등호의 양변은 `Except EvalError Matrix` 타입이다. 행렬은 구조체이므로 두 값이 같다는 것은 두 축과 원소 함수가 모두 같다는 뜻이다.

```lean (name := Equiv)
def Equiv (u v : Expr) : Prop := ∀ ρ, eval ρ u = eval ρ v

instance : HasEquiv Expr := ⟨Equiv⟩
```

두 식이 같다는 것을 보이려면 모든 환경을 다뤄야 하지만, 같지 않다는 것은 환경 하나로 보인다. 아래 보조정리는 이 사실을 쓴다. `observe ρ e`는 결과를 사람이 읽는 형태(모양과 행의 목록, 또는 오류)로 바꾼 것이고, 한 환경에서 두 식의 `observe`가 다르면 두 식은 동치가 아니다. 동치 가정 `heq`를 그 환경에 적용하면 두 결과가 같아지므로 `observe`도 같아지기 때문이다. 이어서 `x + ⟨B⟩`와 `⟨B⟩ + x`의 비동치를 이 보조정리와 환경 $`ρ_D`로 증명한다. `decide`는 두 관찰이 서로 다르다는 사실을 계산으로 확인한다.

```lean (name := not_equiv_of_observe)
theorem not_equiv_of_observe {u v : Expr} {ρ : Env}
    (h : observe ρ u ≠ observe ρ v) : ¬ u ≈ v :=
  fun heq => h (by unfold observe; rw [heq ρ])
```

```lean (name := swapExpr)
def swapExpr : Expr := .add (.lit B) (.var "x")
```

```lean -show
#guard observe ρA swapExpr == .ok ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard observe ρD swapExpr == .error (.shapeMismatch (2, 3) (3, 1))
```

```lean (name := not_equiv_comm)
theorem not_equiv_comm : ¬ sumExpr ≈ swapExpr :=
  not_equiv_of_observe (ρ := ρD) (by decide)
```

기본 성질 세 가지는 정의에서 곧바로 나온다. $`u≈u`이고, $`u≈v`이면 $`v≈u`이며, $`u≈v`이고 $`v≈w`이면 $`u≈w`이다. 등호의 반사·대칭·추이를 모든 $`ρ`에 대해 한 번씩 쓴 것이어서, 아래 접기의 `equiv_refl`, `equiv_symm`, `equiv_trans`는 각각 한 줄이다.

:::disclosure
$`≈`의 반사·대칭·추이를 보이는 Lean 증명

```lean
theorem equiv_refl (e : Expr) : e ≈ e := fun _ => rfl

theorem equiv_symm {u v : Expr} (h : u ≈ v) : v ≈ u := fun ρ => (h ρ).symm

theorem equiv_trans {u v w : Expr} (h₁ : u ≈ v) (h₂ : v ≈ w) : u ≈ w :=
  fun ρ => (h₁ ρ).trans (h₂ ρ)
```
:::

# 전치 한 쌍을 지우는 규칙
%%%
tag := "ch03-s2"
%%%

이제 ‘전치 두 개를 지운다’를 규칙으로 적자. 규칙을 적고 귀납 술어로 옮기는 방식은 _The Hitchhiker’s Guide to Logical Verification_(2026년판, 이하 _Hitchhiker’s Guide_) 9장을 따른다. 그 책은 6.3절에서 규칙 귀납을 도입하고 9장에서 의미론에 쓴다. 판단 $`u⟶v`는 “식 $`u`의 어느 한 자리에서 이중 전치를 한 번 지우면 $`v`가 된다”로 읽는다. 지우는 일은 공리 하나가 맡고, 그 공리를 식의 안쪽에 적용하는 규칙 세 개가 나머지를 맡는다.

*정의 3.2 (쌍 제거 규칙).* 판단 $`u⟶v`는 다음 네 규칙으로 정의한다.

$$`\dfrac{}{\text{T(T(d)) ⟶ d}}\;\textsf{Pair}\qquad \dfrac{\text{u ⟶ v}}{\text{T(u) ⟶ T(v)}}\;\textsf{InT}\qquad \dfrac{\text{u ⟶ v}}{\text{u + r ⟶ v + r}}\;\textsf{InL}\qquad \dfrac{\text{u ⟶ v}}{\text{l + u ⟶ l + v}}\;\textsf{InR}`

Pair에는 전제가 없다. 어떤 식 $`d`에 대해서도 $`T(T(d))`를 $`d`로 바꿀 수 있다는 뜻이다. InT는 “$`u`를 $`v`로 한 번 고칠 수 있으면 $`T(u)`를 $`T(v)`로 한 번 고칠 수 있다”로 읽는다. InL은 같은 일을 덧셈의 왼쪽에서 하고 오른쪽 $`r`은 그대로 둔다. InR은 이렇게 읽는다. “오른쪽 피연산자 $`u`를 $`v`로 한 번 고칠 수 있으면, 왼쪽 $`l`은 그대로 둔 채 $`l+u`를 $`l+v`로 고칠 수 있다.” 리터럴과 변수에는 세 In 규칙이 적용되지 않는다. 규칙은 한 번에 쌍 하나만 지우고, 여러 쌍을 지우는 일은 규칙을 여러 번 쓰는 것이다.

유도를 손으로 만들어 보자. 첫째, $`E⟶x+⟨B⟩`는 $`d=x+⟨B⟩`로 Pair를 한 번 쓴 한 줄짜리 유도다.

$$`\dfrac{}{\text{T(T(x+⟨B⟩)) ⟶ x+⟨B⟩}}\;\textsf{Pair}`

둘째, $`⟨B⟩+T(T(x))⟶⟨B⟩+x`는 맨 위에 $`d=x`인 Pair를 두고 그 아래에 InR을 놓는다. 왼쪽 $`l=⟨B⟩`는 전제 없이 따라온다.

$$`\dfrac{\dfrac{}{\text{T(T(x)) ⟶ x}}\;\textsf{Pair}}{\text{⟨B⟩+T(T(x)) ⟶ ⟨B⟩+x}}\;\textsf{InR}`

셋째, $`T(T(T(x)))⟶T(x)`에는 유도가 둘 있다. 뿌리에서 $`d=T(x)`로 Pair를 쓸 수도 있고, InT 아래에서 $`d=x`로 Pair를 쓸 수도 있다. 규칙은 어느 쌍을 지울지 정하지 않으므로 지울 _위치_가 둘이다. 이 식에서는 두 위치가 같은 결과 $`T(x)`를 낸다.

$$`\dfrac{}{\text{T(T(T(x))) ⟶ T(x)}}\;\textsf{Pair}\qquad \dfrac{\dfrac{}{\text{T(T(x)) ⟶ x}}\;\textsf{Pair}}{\text{T(T(T(x))) ⟶ T(x)}}\;\textsf{InT}`

넷째 식 $`T(T(x))+T(T(y))`는 위치에 따라 결과가 달라진다. 왼쪽 쌍을 지우면 $`x+T(T(y))`를, 오른쪽 쌍을 지우면 $`T(T(x))+y`를 얻고, 두 결과는 서로 다른 식이다. 그러므로 ‘유도가 둘’과 ‘결과가 둘’은 다른 말이다. 유도의 수는 지울 수 있는 위치의 수이고, 결과의 수는 그 위치들이 낳는 서로 다른 식의 수다.

$$`\dfrac{\dfrac{}{\text{T(T(x)) ⟶ x}}\;\textsf{Pair}}{\text{T(T(x))+T(T(y)) ⟶ x+T(T(y))}}\;\textsf{InL}\qquad \dfrac{\dfrac{}{\text{T(T(y)) ⟶ y}}\;\textsf{Pair}}{\text{T(T(x))+T(T(y)) ⟶ T(T(x))+y}}\;\textsf{InR}`

같은 판단을 다른 눈으로도 읽을 수 있다. 세 In 규칙은 결국 쌍이 있는 자리까지 내려가는 길을 한 걸음씩 적는 일이다. 그 길을 따로 적어 보자. 구멍이 하나 있는 문맥 $`C`를 $`C ::= □ \mid T(C) \mid C+e \mid e+C`로 정의하고, $`C[u]`를 구멍 $`□` 자리에 식 $`u`를 끼운 식이라 하자. $`□`는 구멍이 바로 여기라는 뜻이고, $`T(C)`는 한 겹 아래로 들어간다는 뜻이며, $`C+e`와 $`e+C`는 덧셈의 왼쪽 또는 오른쪽으로 들어간다는 뜻이다. 예컨대 $`C=⟨B⟩+T(□)`이면 $`C[T(x)]=⟨B⟩+T(T(x))`이고 $`C[x]=⟨B⟩+T(x)`이다. 이 관점에서는 $`u⟶v`가 “문맥 $`C`와 식 $`d`가 있어 $`u=C[T(T(d))]`이고 $`v=C[d]`”라는 말과 같다.

*사실 (문맥 관점).* $`u⟶v`일 필요충분조건은 어떤 문맥 $`C`와 식 $`d`에 대해 $`u=C[T(T(d))]`이고 $`v=C[d]`인 것이다.

_증명._ 두 방향을 따로 보인다. 먼저 규칙에서 문맥으로 가는 방향이다. $`u⟶v`의 유도에 대한 규칙 귀납으로, 유도의 맨 아래에서 마지막으로 쓴 규칙이 무엇인지에 따라 경우를 나눈다. _Pair:_ $`C=□`로 놓으면 $`u=T(T(d))`이고 $`v=d`다. _InT:_ 귀납가정이 $`u'=C'[T(T(d))]`이고 $`v'=C'[d]`인 $`C'`와 $`d`를 준다. $`C=T(C')`로 놓으면 $`T(u')=C[T(T(d))]`이고 $`T(v')=C[d]`다. _InL:_ 결론이 $`u'+r` 꼴이므로 $`C=C'+r`이다. _InR:_ 결론이 $`l+u'` 꼴이므로 $`C=l+C'`이다.

거꾸로 문맥에서 규칙으로 가는 방향은 $`C`의 구조에 대한 귀납이다. $`C=□`이면 $`T(T(d))⟶d`가 곧 Pair다. $`C=T(C')`이면 귀납가정 $`C'[T(T(d))]⟶C'[d]`에 InT를 쓴다. $`C=C'+r`이면 InL을, $`C=l+C'`이면 InR을 쓴다. 예를 들어 위의 둘째 유도는 $`C=⟨B⟩+□`, $`d=x`이고, 셋째 유도의 두 가지는 $`C=□`, $`d=T(x)`와 $`C=T(□)`, $`d=x`다. □

규칙을 잘못 적으면 어떻게 되는지도 한 번 보자. Pair를 $`T(d)⟶d`로 잘못 적었다고 하자. 이는 모든 전치를 지우는 규칙이며, §3.6에서 `badDrop`이라 부를 결함과 같다. $`ρ_A`에서 $`d=x`이면 왼쪽 $`T(x)`의 값은 3×2 행렬 $`τ(A)`이고 오른쪽 $`x`의 값은 2×3 행렬 $`A`다. 모양이 이미 다르므로 두 식은 동치가 아니다. 뒤에서 증명할 건전성 정리가 Pair 경우에서 무너진다는 뜻이다. 규칙 하나를 잘못 적으면 정리 전체가 무너지므로, 증명하기 전에 규칙을 소리 내어 읽어 보는 일이 의미가 있다. _Hitchhiker’s Guide_ 9.4절도 대입 규칙에서 변수 이름 하나를 잘못 쓰면 임의의 변수를 바꾸는 비결정성이 생긴다고 경고한다.

# 규칙이 결과를 바꾸지 않는 이유
%%%
tag := "ch03-s3"
%%%

이제 식 한가운데서 전치 두 개를 지워 보자. 그 부분의 계산 결과가 같다면, 그것을 포함한 덧셈도 같은 결과를 낼까? 증명은 이 질문을 둘로 쪼개 차례로 푼다. 첫째 질문은 지우는 자리 자체에 관한 것이다. 어떤 식 $`d`를 두 번 뒤집어도 $`d`의 결과가 그대로인가? 보조정리 3.3이 답한다. 둘째 질문은 그 자리를 둘러싼 식에 관한 것이다. 부분식의 결과가 같으면, 그것을 포함한 식의 결과도 같은가? 합동 사실이 답한다. 정리 3.4는 $`u⟶v`의 유도 나무를 따라가며, 맨 아래의 Pair에는 첫째 답을, 그 위에 한 겹씩 쌓인 InT·InL·InR에는 둘째 답을 쓴다.

*보조정리 3.3 (전치 한 쌍).* 모든 식 $`d`에 대해 $`T(T(d))≈d`이다.

_증명._ 환경 $`ρ`를 임의로 잡는다. 전치의 평가 등식을 두 번 쓰면 $`\mathrm{eval}\ ρ\ (T(T(d)))`는 $`\mathrm{eval}\ ρ\ d`의 결과에 $`τ`를 두 번 적용한 것이다. 그러므로 $`\mathrm{eval}\ ρ\ d`의 결과가 무엇인지로 경우를 나누면 된다. $`d`가 덧셈을 얼마나 많이 품고 있든 경우는 둘뿐이다. 증명은 $`d`의 결과만 보고 $`d`의 모양은 보지 않기 때문이다.

_경우 $`d`가 오류 $`δ`로 실패할 때._ 전치는 오류를 그대로 전달하므로 $`T(T(d))`의 결과도 $`\mathrm{error}(δ)`이고, $`d`의 결과도 $`\mathrm{error}(δ)`이다. 양변이 같다.

_경우 $`d`가 행렬 $`m`을 낼 때._ $`T(T(d))`의 결과는 $`\mathrm{ok}(τ(τ(m)))`이다. 1장의 행렬 법칙 $`τ(τ(m))=m`에 따라 이는 $`\mathrm{ok}(m)`이고, $`d`의 결과와 같다. □

구체적인 두 입력으로 두 경우를 확인하자. $`d=x+⟨B⟩`이고 $`ρ=ρ_A`이면 $`d`의 결과가 $`\mathrm{ok}(S)`이므로 둘째 경우다. $`T(T(d))`는 $`τ(τ(S))=S`를 내고, $`S`는 $`d`의 결과와 같다. $`ρ=ρ_D`이면 $`d`의 결과가 $`\mathrm{error}(\mathrm{mismatch}(3×1,\,2×3))`이므로 첫째 경우이고, 두 전치가 이 오류를 두 번 전달한다. 앞의 표가 이미 이 두 줄을 보였다. 보조정리가 새로 말하는 것은 어떤 $`d`와 어떤 $`ρ`에서도 두 경우 중 하나가 일어난다는 점이다.

둘째 질문으로 넘어가자. 아래 세 사실은 각각 전치의 자식, 덧셈의 왼쪽, 덧셈의 오른쪽을 고쳐 쓸 때 쓰인다. 부분식을 바꿔 끼워도 동치가 유지된다는 이 성질은 _Hitchhiker’s Guide_ 11.8절이 프로그램 동치의 합동 규칙으로 다루는 것이다.

*합동 사실.* $`u≈v`이면 (ⓐ) $`T(u)≈T(v)`, (ⓑ) 모든 $`r`에 대해 $`u+r≈v+r`, (ⓒ) 모든 $`l`에 대해 $`l+u≈l+v`이다.

_증명._ 환경 $`ρ`를 잡고 가정에서 $`\mathrm{eval}\ ρ\ u=\mathrm{eval}\ ρ\ v`를 얻는다.

(ⓐ) $`T(u)`의 결과는 $`u`의 결과에 $`τ`를 적용한 것(오류이면 그대로)이므로 $`u`의 결과만으로 정해진다. 두 결과가 같으므로 $`T(u)`와 $`T(v)`의 결과도 같다.

(ⓑ) $`u+r`의 결과는 $`u`의 결과, $`r`의 결과, 덧셈 검사의 순서로만 정해진다. $`u`의 결과를 같은 $`v`의 결과로 바꿔도 이어지는 계산이 같으므로 결과가 같다.

(ⓒ) $`l+u`는 먼저 $`l`의 결과를 본다. _$`l`이 오류 $`δ`로 실패하면_ $`l+u`와 $`l+v` 모두 오른쪽을 보지 않고 $`\mathrm{error}(δ)`로 끝난다. _$`l`이 행렬 $`a`를 내면_ 이어서 $`u`와 $`v`의 결과를 보는데, 두 결과가 같으므로 이어지는 계산도 같다. □

(ⓒ)의 두 경우는 도입에서 던진 두 덧셈에 각각 대응한다. 첫째 경우는 왼쪽이 먼저 실패하는 $`(⟨B⟩+⟨D⟩)+T(T(x))`다. $`l=⟨B⟩+⟨D⟩`는 어느 환경에서도 $`\mathrm{mismatch}(2×3,\,3×1)`로 실패하고, 오른쪽의 두 전치를 지운 $`(⟨B⟩+⟨D⟩)+x`도 같은 오류로 끝난다. 오른쪽이 평가되지 않으므로 오른쪽을 어떻게 고쳤는지가 결과에 나타날 수 없다. 둘째 경우는 $`⟨B⟩+T(T(x))`다. $`ρ_D`에서 $`l=⟨B⟩`는 $`B`를 내고 오른쪽 $`T(T(x))`는 $`τ(τ(D))=D`를 낸다. 2×3과 3×1은 두 축이 모두 다르므로 $`\mathrm{mismatch}(2×3,\,3×1)`이다. 두 전치를 지운 $`⟨B⟩+x`도 $`B`와 $`D`를 더하다 같은 오류를 낸다. 오른쪽 결과가 같으니 전체 결과가 같다. 두 환경에서 이 식의 앞뒤를 표로 모으면 다음과 같다. $`B+A`는 원소별로 $`1+A[i,j]`이므로 $`S`다.

:::table +header
*
  * 식
  * $`ρ_A`에서의 결과
  * $`ρ_D`에서의 결과
*
  * $`⟨B⟩+T(T(x))`
  * 오른쪽이 $`τ(τ(A))=A`, 합 $`B+A=S`
  * 오른쪽이 $`τ(τ(D))=D`, $`\mathrm{mismatch}(2×3,\,3×1)`
*
  * $`⟨B⟩+x`
  * 오른쪽이 $`A`, 합 $`B+A=S`
  * 오른쪽이 $`D`, $`\mathrm{mismatch}(2×3,\,3×1)`
:::

*정리 3.4 (규칙의 건전성).* $`u⟶v`이면 $`u≈v`이다.

_증명._ $`u⟶v`의 유도에 대한 규칙 귀납이다. 유도는 네 규칙으로 쌓은 유한한 나무이므로, 규칙마다 전제의 결론에서 성질이 성립한다고 가정하고(귀납가정) 규칙의 결론에서 성립함을 보이면 된다. 2장에서 정리 2.2의 정방향을 증명할 때 쓴 방법이다.

_경우 Pair._ 결론이 $`T(T(d))⟶d`이고, 보조정리 3.3이 $`T(T(d))≈d`를 준다.

_경우 InT._ 전제 $`u⟶v`에 대한 귀납가정이 $`u≈v`이다. 합동 사실 (ⓐ)가 $`T(u)≈T(v)`를 준다.

_경우 InL._ 귀납가정 $`u≈v`에 (ⓑ)를 쓰면 $`u+r≈v+r`이다.

_경우 InR._ 귀납가정 $`u≈v`에 (ⓒ)를 쓰면 $`l+u≈l+v`이다. 도입에서 던진 질문, 곧 왼쪽이 먼저 실패하는 덧셈에서도 오른쪽을 고쳐 써도 되느냐는 질문에 이 경우가 답한다. 왼쪽 $`l`이 실패하면 두 식이 모두 그 오류로 끝나고, 성공하면 같은 왼쪽 값 다음에 귀납가정이 오른쪽의 결과를 같게 한다. □

정리 3.4에서 따름 두 가지가 나온다. 첫째, $`≈`는 등식으로 정의했으므로 반사·대칭·추이 관계다. 그래서 규칙을 여러 번 써서 $`u⟶^{*}v`를 얻으면 각 걸음이 결과를 보존하므로 $`u≈v`이다. 여기서 $`u⟶^{*}v`는 규칙을 0번 이상 쓴 열이다. 0번이면 $`u`와 $`v`는 같은 식이고 $`u≈u`는 반사성이다. 둘째, 같은 결론을 문맥 관점으로도 얻는다. $`u≈v`이면 모든 문맥 $`C`에 대해 $`C[u]≈C[v]`이다. $`C`의 구조에 대한 귀납으로, $`C=□`이면 가정 그대로이고 $`C=T(C')`, $`C=C'+r`, $`C=l+C'`이면 귀납가정에 (ⓐ), (ⓑ), (ⓒ)를 각각 쓴다. 이 사실을 보조정리 3.3에 쓰면 모든 문맥 $`C`와 식 $`d`에 대해 $`C[T(T(d))]≈C[d]`이다. 문맥 관점으로 읽으면 이것이 정리 3.4의 다른 표현이다.

# Lean에서 규칙과 동치
%%%
tag := "ch03-s4"
%%%

Lean에서 규칙 네 개는 귀납 술어 `Rewrites`의 생성자 `pair`, `inT`, `inL`, `inR`과 하나씩 대응한다. 2장에서 평가 판단을 귀납 술어로 쓴 것과 같은 형식이다. 전제가 있는 규칙은 생성자의 인자로, 규칙의 결론은 생성자가 만드는 타입으로 간다. `u`와 `v`는 전제의 타입에서 정해지므로 중괄호로 감추고, `inL`의 `r`과 `inR`의 `l`은 전제에 나오지 않는 식이어서 명시 인자로 둔다.

```lean (name := Rewrites)
inductive Rewrites : Expr → Expr → Prop where
  | pair (d : Expr) : Rewrites (.trans (.trans d)) d
  | inT {u v : Expr} : Rewrites u v → Rewrites (.trans u) (.trans v)
  | inL {u v : Expr} (r : Expr) : Rewrites u v → Rewrites (.add u r) (.add v r)
  | inR (l : Expr) {u v : Expr} : Rewrites u v → Rewrites (.add l u) (.add l v)
```

이 술어를 함수가 아닌 관계로 쓰는 이유를 짚어 두자. 2장이 평가를 함수에 더해 규칙으로도 적은 것은 평가의 _순서와 전제_를 드러내기 위해서였다. 왼쪽 오류 규칙은 오른쪽 전제를 요구하지 않고, 오른쪽 오류 규칙은 왼쪽이 성공했다는 전제를 요구한다. 이 장의 규칙은 다른 이유로 관계가 맞다. 규칙이 지울 위치를 정하지 않으므로 한 식에서 여러 걸음이 가능하고, 어느 위치를 고르든 의미가 보존된다는 사실을 선택과 무관하게 한 번에 증명하려면 함수가 아니라 관계가 필요하다. 위치를 정한 함수는 §3.5에서 따로 정의한다. 손으로 쓴 유도는 생성자를 적용한 항이며, 밑줄은 Lean이 결론의 모양에서 채운다.

```lean (name := derivations)
example : Rewrites bigE sumExpr := .pair _

example : Rewrites (.add (.lit B) (.trans (.trans (.var "x")))) swapExpr :=
  .inR _ (.pair _)

example : Rewrites (.trans (.trans (.trans (.var "x")))) (.trans (.var "x")) := .pair _

example : Rewrites (.trans (.trans (.trans (.var "x")))) (.trans (.var "x")) :=
  .inT (.pair _)
```

둘째 예의 `.inR _ (.pair _)`가 앞 절의 둘째 유도다. 바깥 `.inR`은 왼쪽 식을 인자로 받고(밑줄), 안쪽 `.pair`는 지울 식 $`d=x`를 인자로 받는다(밑줄). 마지막 두 예는 같은 판단 $`T(T(T(x)))⟶T(x)`를 증명하는 서로 다른 두 항(`.pair _`와 `.inT (.pair _)`)이며 둘 다 타입 검사를 통과한다. 지울 위치가 둘이라는 뜻이다.

이제 정리 3.4를 Lean으로 옮기자. 먼저 보조정리 3.3이다. 얻어야 할 등식은 `eval ρ (T (T d)) = eval ρ d`이다. 산문 증명의 각 줄이 Lean의 어느 줄에 해당하는지는 코드 뒤의 표로 정리한다.

```lean (name := trans_trans)
theorem trans_trans (d : Expr) : Expr.trans (.trans d) ≈ d := by
  intro ρ
  simp only [eval]
  cases eval ρ d with
  | error δ => rfl
  | ok m =>
    change Except.ok (transpose (transpose m)) = Except.ok m
    rw [transpose_twice]
```

:::table +header
*
  * §3.3의 산문 증명
  * Lean 코드
*
  * 환경 $`ρ`를 임의로 잡는다.
  * `intro ρ`
*
  * 전치의 평가 등식을 두 번 쓴다.
  * `simp only [eval]`
*
  * $`\mathrm{eval}\ ρ\ d`의 결과로 경우를 나눈다.
  * `cases eval ρ d with`
*
  * 오류이면 양변이 같은 오류다.
  * `| error δ => rfl`
*
  * 행렬 $`m`이면 $`τ(τ(m))=m`이다.
  * `change …`, `rw [transpose_twice]`
:::

표에서 눈여겨볼 곳은 세 군데다. `simp only [eval]`은 목표의 `eval ρ (T (T d))`를 전치 등식으로 두 번 펼쳐, `eval ρ d`를 `do` 블록 두 겹이 감싼 모양으로 만든다. `cases eval ρ d with`는 변수가 아니라 계산된 값을 대상으로 하며, 그 식이 목표 안에 나타난 모든 자리를 한꺼번에 `Except.error δ` 또는 `Except.ok m`으로 바꾼다. 성공 가지에서는 `change`로 목표를 우리가 아는 모양으로 다시 적는다. `change`는 새 목표가 현재 목표와 정의상 같은지만 확인하는 전술이며, 여기서는 중첩된 `do` 블록이 `ok` 위에서 풀려 `ok (transpose (transpose m))`이 되는 계산이다.

합동 사실 세 개는 각각 `simp only [eval, h ρ]` 한 줄이다. 이 줄은 목표의 `eval`을 펼친 뒤, 가정에서 얻은 `eval ρ u = eval ρ v`로 `eval ρ u`가 나타난 자리를 `eval ρ v`로 바꿔 양변을 같게 만든다. 산문 증명이 (ⓒ)에서 나눈 두 경우는 Lean에서 따로 나눌 필요가 없다. 두 식의 `eval`을 펼치면 `u`와 `v`의 결과가 나오는 한 자리만 다르고 `h ρ`가 그 자리를 바꿔 쓰기 때문이다. 왼쪽이 실패해 그 자리에 이르지 못하는 경우에는 두 식이 어차피 같은 항으로 남는다.

```lean (name := congr)
theorem congr_trans {u v : Expr} (h : u ≈ v) : Expr.trans u ≈ Expr.trans v := by
  intro ρ
  simp only [eval, h ρ]

theorem congr_addL {u v : Expr} (r : Expr) (h : u ≈ v) : Expr.add u r ≈ Expr.add v r := by
  intro ρ
  simp only [eval, h ρ]

theorem congr_addR (l : Expr) {u v : Expr} (h : u ≈ v) : Expr.add l u ≈ Expr.add l v := by
  intro ρ
  simp only [eval, h ρ]
```

정리 3.4의 증명에서는 `induction h with`가 만드는 네 가지가 §3.3의 네 경우다. 가지의 이름이 생성자 이름이고 귀납가정은 `ih`로 받는다. 각 가지는 위의 사실을 한 번 쓰는 줄이다.

```lean (name := Rewrites_sound)
theorem Rewrites.sound {u v : Expr} (h : Rewrites u v) : u ≈ v := by
  induction h with
  | pair d => exact trans_trans d
  | inT _ ih => exact congr_trans ih
  | inL r _ ih => exact congr_addL r ih
  | inR l _ ih => exact congr_addR l ih
```

```lean -show
#guard observe ρD (.add (.lit B) (.trans (.trans (.var "x")))) ==
  .error (.shapeMismatch (2, 3) (3, 1))
#guard observe ρA (.add (.add (.lit B) (.lit D)) (.trans (.trans (.var "x")))) ==
  .error (.shapeMismatch (2, 3) (3, 1))
#guard observe ρA (.add (.add (.lit B) (.lit D)) (.var "x")) ==
  .error (.shapeMismatch (2, 3) (3, 1))
```

여기까지가 정리 3.4의 Lean 대응이다. 이제부터는 증명의 줄기에서 잠시 벗어나, 규칙을 다룰 때 쓰는 도구를 차례로 본다. 문맥과 그 동치, 규칙을 0번 이상 쓴 열, 결과가 갈리는 식, 역전 규칙, 잘못 적은 규칙, 그리고 Lean 증명에서 자주 걸리는 점 표기다. 아래 조각은 구멍 하나짜리 문맥을 귀납 타입으로 쓰고 $`C[u]`를 `plug C u`로 정의한다.

```lean (name := Ctx)
inductive Ctx where
  | hole
  | trans (c : Ctx)
  | addL (c : Ctx) (r : Expr)
  | addR (l : Expr) (c : Ctx)

def plug : Ctx → Expr → Expr
  | .hole, u => u
  | .trans c, u => .trans (plug c u)
  | .addL c r, u => .add (plug c u) r
  | .addR l c, u => .add l (plug c u)
```

다음 정리가 §3.2의 ‘문맥 관점’ 사실이다. 증명은 그곳의 산문 증명을 줄마다 옮긴 것이어서 본문에서 되풀이하면 길이만 늘어나므로 아래 접기에 둔다. 첫 방향은 `Rewrites`의 유도에 대한 귀납이고 규칙마다 문맥을 한 겹 씌운다. 둘째 방향은 문맥에 대한 귀납이고 한 겹마다 생성자를 하나 쓴다.

:::disclosure
문맥 관점 사실의 Lean 증명 (`rewrites_iff_ctx`)

이 증명은 본문에서 쓰지 않은 전술 세 가지를 쓴다. `constructor`는 `↔`를 두 방향으로 가른다. `obtain`은 `∃`와 `∧`를 풀어 문맥과 식을 꺼낸다. `rintro`는 도입과 풀기를 한 번에 하고, 등식은 대입으로 없앤다.

```lean
theorem rewrites_iff_ctx {u v : Expr} :
    Rewrites u v ↔ ∃ (C : Ctx) (d : Expr),
      u = plug C (.trans (.trans d)) ∧ v = plug C d := by
  constructor
  · intro h
    induction h with
    | pair d => exact ⟨.hole, d, rfl, rfl⟩
    | inT _ ih =>
      obtain ⟨C, d, hu, hv⟩ := ih
      exact ⟨.trans C, d, by rw [hu]; rfl, by rw [hv]; rfl⟩
    | inL r _ ih =>
      obtain ⟨C, d, hu, hv⟩ := ih
      exact ⟨.addL C r, d, by rw [hu]; rfl, by rw [hv]; rfl⟩
    | inR l _ ih =>
      obtain ⟨C, d, hu, hv⟩ := ih
      exact ⟨.addR l C, d, by rw [hu]; rfl, by rw [hv]; rfl⟩
  · rintro ⟨C, d, rfl, rfl⟩
    induction C with
    | hole => exact .pair d
    | trans c ih => exact .inT ih
    | addL c r ih => exact .inL r ih
    | addR l c ih => exact .inR l ih
```

마지막 예는 §3.2의 둘째 유도를 문맥으로 읽은 것이다. $`C=⟨B⟩+□`, $`d=x`이다.

```lean
example : ∃ (C : Ctx) (d : Expr),
    Expr.add (.lit B) (.trans (.trans (.var "x"))) = plug C (.trans (.trans d)) ∧
    swapExpr = plug C d := ⟨.addR (.lit B) .hole, .var "x", rfl, rfl⟩
```
:::

문맥 판의 따름과, 규칙을 0번 이상 쓴 열의 건전성은 정리 3.4와 같은 형식이다. `congr_ctx`는 문맥에 대한 귀납이다. `Steps`는 반사 가지와 ‘규칙 한 걸음 뒤에 열이 이어지는’ 가지를 가진 귀납 술어이고, `Steps.sound`는 열의 길이에 대한 귀납으로 정리 3.4와 추이성을 합친다. `Steps`는 과제 [C03-REACH](chapter-03/index.html#C03-REACH)와 [C03-WRAP](chapter-03/index.html#C03-WRAP)이 쓴다.

```lean (name := congr_ctx)
theorem congr_ctx (C : Ctx) {u v : Expr} (h : u ≈ v) : plug C u ≈ plug C v := by
  induction C with
  | hole => exact h
  | trans c ih => exact congr_trans ih
  | addL c r ih => exact congr_addL r ih
  | addR l c ih => exact congr_addR l ih
```

```lean (name := Steps)
inductive Steps : Expr → Expr → Prop where
  | refl (e : Expr) : Steps e e
  | step {u v w : Expr} : Rewrites u v → Steps v w → Steps u w

theorem Steps.sound {u v : Expr} (h : Steps u v) : u ≈ v := by
  induction h with
  | refl e => exact equiv_refl e
  | step r _ ih => exact equiv_trans r.sound ih
```

§3.2에서 결과가 둘로 갈린 식 $`T(T(x))+T(T(y))`를 Lean으로 확인해 보자. 한 걸음 결과가 서로 다른 식이라는 진술 `two_results_differ`는 `intro h; cases h`로 증명한다. 두 식의 덧셈 왼쪽이 각각 `.var`와 `.trans`로 서로 다른 생성자여서, 등식 가정을 경우 분석하면 남는 경우가 없기 때문이다. 마지막 두 예는 두 길이 모두 두 걸음 뒤에 $`x+y`에 이르는 `Steps` 항이다. 이 식에서는 갈라진 두 길이 다시 만나지만, 일반 체계에서 그렇다는 정리는 아니다(§3.8).

```lean (name := two_results)
def twoPairs : Expr := .add (.trans (.trans (.var "x"))) (.trans (.trans (.var "y")))

example : Rewrites twoPairs (.add (.var "x") (.trans (.trans (.var "y")))) :=
  .inL _ (.pair _)

example : Rewrites twoPairs (.add (.trans (.trans (.var "x"))) (.var "y")) :=
  .inR _ (.pair _)

theorem two_results_differ :
    Expr.add (.var "x") (.trans (.trans (.var "y"))) ≠
      Expr.add (.trans (.trans (.var "x"))) (.var "y") := by
  intro h
  cases h

example : Steps twoPairs (.add (.var "x") (.var "y")) :=
  .step (.inL _ (.pair _)) (.step (.inR _ (.pair _)) (.refl _))

example : Steps twoPairs (.add (.var "x") (.var "y")) :=
  .step (.inR _ (.pair _)) (.step (.inL _ (.pair _)) (.refl _))
```

규칙을 설계할 때 유용한 보조정리가 하나 더 있다. 잎에는 어떤 규칙도 적용되지 않는다. 규칙의 왼쪽 변은 `.trans (.trans d)`, `.trans u`, `.add u r`, `.add l u` 꼴뿐이고 변수와 맞는 것이 없으므로, `h : Rewrites (.var x) v`를 경우 분석하면 남는 경우가 하나도 없다. `nomatch h`는 이 사실을 한 줄로 쓴다. _Hitchhiker’s Guide_ 9.4절의 역전 규칙과 같은 구실이다. 판단이 어떤 모양에서 성립하는지를 거꾸로 읽는 도구이며, “이 식은 더 고칠 수 없다”를 증명할 때 쓴다. 연습 [C03-CONTEXT](chapter-03/index.html#C03-CONTEXT) 「문맥으로 읽기」에서 $`T(x)+T(y)`에 이 방법을 쓴다.

```lean (name := leaf_stuck)
theorem leaf_stuck (x : String) (v : Expr) : ¬ Rewrites (.var x) v :=
  fun h => nomatch h
```

역전 규칙은 잎에서만 쓸모 있는 것이 아니다. 전치로 시작하는 식에는 두 판단 가운데 하나만 적용된다. 규칙 Pair가 쓰였다면 $`u` 자신이 $`T(d)`이고 결과가 $`d`다. 규칙 InT가 쓰였다면 결과가 $`T(w)`이고 $`u⟶w`이다. 이 두 선택지를 하나의 선언 명제로 쓴 것이 `rewrites_trans_inv`다. 증명은 `cases h`로 두 생성자만 남기고 각 경우에서 증거를 곧바로 내놓는다. 눈에 띄는 점은 `pair` 가지에서 `d`를 이름으로 쓰지 않고 `_`로 쓴다는 것이다. `cases`가 지표 $`v=d`를 풀면서 `d`를 `v`로 합쳐 버리기 때문이다.

```lean (name := rewrites_trans_inv)
theorem rewrites_trans_inv {u v : Expr} (h : Rewrites (.trans u) v) :
    (∃ d, u = .trans d ∧ v = d) ∨ (∃ w, v = .trans w ∧ Rewrites u w) := by
  cases h with
  | pair _ => exact .inl ⟨_, rfl, rfl⟩
  | inT h₁ => exact .inr ⟨_, rfl, h₁⟩
```

역전 규칙을 거듭 쓰면 $`T(T(T(x)))`를 한 걸음 고친 결과가 지운 위치와 상관없이 $`T(x)`뿐임을 증명할 수 있다. 증명은 역전을 세 번 적용하는 경우 분석이다. 첫 역전에서 Pair라면 결과가 $`T(x)`이고, InT라면 $`T(T(x))`에 대한 둘째 역전이 같은 모양으로 갈리며, 둘째 역전의 InT는 $`T(x)`에 대한 셋째 역전으로 이어진다. 셋째에서는 Pair가 $`x=T(d)`를 요구해 불가능하고, InT는 $`x⟶w`를 요구해 잎의 보조정리에 걸린다. 증명이 길어서 아래 접기에 둔다. 결과가 하나뿐인 것은 이 식에서만 그렇다. $`T(T(x))+T(T(y))`처럼 위치마다 결과가 다른 식도 있다.

:::disclosure
한 걸음의 결과가 하나뿐이라는 Lean 증명 (`three_unique`)

`rcases`는 선언 명제(`∨`)와 존재(`∃`)를 한 번에 가르고 풀어 쓴다.

```lean
theorem three_unique (v : Expr)
    (h : Rewrites (.trans (.trans (.trans (.var "x")))) v) : v = .trans (.var "x") := by
  rcases rewrites_trans_inv h with ⟨d, hd, rfl⟩ | ⟨w, rfl, h₁⟩
  · cases hd; rfl
  · rcases rewrites_trans_inv h₁ with ⟨d, hd, rfl⟩ | ⟨w₂, rfl, h₂⟩
    · cases hd; rfl
    · rcases rewrites_trans_inv h₂ with ⟨d, hd, rfl⟩ | ⟨w₃, rfl, h₃⟩
      · cases hd
      · exact (leaf_stuck _ _ h₃).elim
```
:::

잘못 적은 규칙도 Lean이 잡는다. 아래 `BadRewrites`는 §3.2에서 본 오기, 곧 Pair 자리에 $`T(d)⟶d`를 적은 판단이다. 이 판단이 건전하다는 진술 “모든 `BadRewrites u v`에 대해 `u ≈ v`”를 가정하고, 그 가정을 $`d=x`인 규칙 하나에 적용하면 `x`와 `T(x)`의 동치를 얻는다. $`ρ_A`에서 두 식을 `observe`하면 모양이 2×3과 3×2로 달라 `decide`가 모순을 이끈다. 정리 3.4의 Pair 경우가 보조정리 3.3을 요구하는 바로 그 자리에서 오기가 걸린다.

```lean (name := badPair)
inductive BadRewrites : Expr → Expr → Prop where
  | pair (d : Expr) : BadRewrites (.trans d) d

theorem BadRewrites.not_sound : ¬ ∀ {u v : Expr}, BadRewrites u v → u ≈ v := by
  intro h
  exact not_equiv_of_observe (ρ := ρA) (by decide) (h (BadRewrites.pair (.var "x")))
```

끝으로 Lean 증명을 쓰다 보면 점 표기에서 걸리는 지점이 있다. `≈`의 양변이 모두 `.trans (.trans d)`나 `.var x`처럼 점으로 시작하는 식이면 Lean이 양변의 타입을 정하지 못한다. 실제 오류는 “Invalid dotted identifier notation: The expected type of `.trans` could not be determined”이다. 한쪽에 `Expr.`를 붙여 타입을 알려 주면 해결된다. 위의 `congr_trans`와 `trans_trans`가 `Expr.trans …`로 시작하는 까닭이다. 한편 `≈`는 `HasEquiv.Equiv`이고 `Equiv`는 `∀ ρ, …`로 정의되어 있는데도 `intro ρ`가 곧바로 통하는 것은, 이 전술이 목표를 정의 위로 펼쳐 환경 하나를 소개하기 때문이다.

# 한 번의 순회로 모두 지우기
%%%
tag := "ch03-s5"
%%%

규칙은 어느 쌍을 지울지 정하지 않는다. 컴파일러에 넣으려면 입력을 받아 식 하나를 돌려주는 함수가 필요하다. 가장 단순한 설계는 식을 아래에서 위로 한 번 훑으면서, 전치를 만나는 자리마다 이미 접은 자식을 보고 결정하는 것이다. 순회 자체는 함수 $`\mathrm{walk}\ f`가 맡고, 전치 한 겹을 어떻게 다룰지는 인자 $`f`가 정한다.

*정의 3.5 (순회와 최적화).* $`\mathrm{walk}\ f`는 리터럴과 변수를 그대로 두고, 덧셈에서는 두 자식을 각각 제자리에서 접으며, 전치 $`T(c)`에서는 자식 $`c`를 먼저 접은 뒤 그 결과에 $`f`를 적용한다. $`\mathrm{cancelPair}(c)`는 $`c=T(d)`이면 $`d`를, 그 밖에는 $`T(c)`를 돌려준다. 최적화기는 $`\mathrm{opt}=\mathrm{walk}\ \mathrm{cancelPair}`이다.

```lean (name := walk)
def walk (f : Expr → Expr) : Expr → Expr
  | .lit m => .lit m
  | .var x => .var x
  | .trans e => f (walk f e)
  | .add l r => .add (walk f l) (walk f r)
```

```lean (name := cancelPair)
def cancelPair : Expr → Expr
  | .trans d => d
  | c => .trans c

def opt (e : Expr) : Expr := walk cancelPair e
```

$`\mathrm{cancelPair}`는 “새로 만든 $`T(c)`에서 $`c` 자신이 이미 $`T`로 시작하면 그 쌍을 지운다”는 일을 한다. $`c`가 리터럴, 변수, 덧셈이면 쌍이 없으므로 $`T`를 그대로 씌운다. $`\mathrm{walk}`는 자식을 먼저 접은 뒤에 이 함수를 부르므로, 이 함수는 자식이 이미 접혔다고 믿고 쓸 수 있다. 아래 표가 안쪽에서 바깥으로 접는 과정을 보여 준다. 예컨대 $`E`는 덧셈 노드에서 두 잎이 그대로여서 안쪽에서 $`x+⟨B⟩`를 얻고, 안쪽 전치에서는 $`c=x+⟨B⟩`가 덧셈이므로 $`T(x+⟨B⟩)`가 되며, 바깥 전치에서는 $`c`가 $`T`로 시작하므로 쌍이 지워져 $`x+⟨B⟩`가 남는다.

:::table +header
*
  * 식
  * 안쪽에서 바깥으로 접은 과정
  * $`\mathrm{opt}`의 결과
*
  * $`T(x)`
  * $`\mathrm{cancelPair}(x)=T(x)`
  * $`T(x)`
*
  * $`T(T(x))`
  * $`T(x)` → $`\mathrm{cancelPair}(T(x))=x`
  * $`x`
*
  * $`T(T(T(x)))`
  * $`T(x)` → $`x` → $`\mathrm{cancelPair}(x)=T(x)`
  * $`T(x)`
*
  * $`E=T(T(x+⟨B⟩))`
  * $`x+⟨B⟩` → $`\mathrm{cancelPair}(x+⟨B⟩)=T(x+⟨B⟩)` → $`\mathrm{cancelPair}(T(x+⟨B⟩))=x+⟨B⟩`
  * $`x+⟨B⟩`
:::

표의 네 줄은 Lean이 `rfl`로 확인한다. 두 쪽의 정의를 펼쳐 계산하면 같은 식이 되기 때문이다. 이 장은 이런 계산 예를 보편 정리 3.8로 올리는 데까지 간다.

```lean (name := opt_examples)
example : opt (.trans (.var "x")) = .trans (.var "x") := rfl
example : opt (.trans (.trans (.var "x"))) = .var "x" := rfl
example : opt (.trans (.trans (.trans (.var "x")))) = .trans (.var "x") := rfl
example : opt bigE = sumExpr := rfl
```

```lean -show
#guard observe ρA (opt bigE) == observe ρA bigE
#guard observe ρD (opt bigE) == observe ρD bigE
```

$`\mathrm{opt}`는 규칙이 아니라 함수이지만 결과는 규칙과 맞는다. $`T(T(T(x)))`는 어느 위치를 지워도 $`T(x)`이고 함수가 낸 결과도 $`T(x)`이다. 다만 이 장이 증명하는 것은 ‘함수의 결과가 규칙의 결과와 같다’가 아니라 ‘함수가 의미를 바꾸지 않는다’이다. $`\mathrm{opt}(e)`가 $`e`에서 규칙을 유한 번 써서 얻어진다는 도달 가능성은 별개의 성질이며 과제 [C03-REACH](chapter-03/index.html#C03-REACH)가 다룬다. 정리 3.6이 증명할 성질은 $`P(e):\ \mathrm{walk}\ f\ e≈e`이고, 식의 구조에 대해 귀납한다. 먼저 귀납 원리를 분명히 해 두자. 식은 유한한 나무이므로 다음이 성립한다.

*식에 대한 구조적 귀납.* 성질 $`P`가 (i) 모든 리터럴 $`⟨m⟩`과 (ii) 모든 변수 $`x`에서 성립하고, (iii) $`P(c)`이면 $`P(T(c))`이고, (iv) $`P(l)`과 $`P(r)`이면 $`P(l+r)`이면, 모든 식 $`e`에 대해 $`P(e)`이다.

이유는 이렇다. $`P(e)`가 거짓인 식이 있다면 그중 가장 작은 식이 있다. 그 식이 잎이면 (i)이나 (ii)에 걸리고, 전치나 덧셈이면 자식이 더 작으므로 $`P`를 만족하여 (iii)이나 (iv)에 걸린다. 어느 쪽이든 모순이다. (iii)과 (iv)의 전제 $`P(c)`, $`P(l)`, $`P(r)`이 *귀납가정*이다. 식에 대한 이번 귀납에서 귀납가정이 나오는 곳은 이 둘뿐이다. §3.3과 §3.4의 규칙 귀납에서는 유도 나무가 귀납의 대상이고 규칙의 전제가 귀납가정이다. 여기서는 식 자체의 모양으로 경우를 나눈다.

$`\mathrm{walk}`에 넣을 $`f`에게 요구할 조건은 국소 법칙이다. $`\mathrm{walk}`가 $`f`를 적용하는 순간 자식은 이미 접힌 상태이므로 어떤 모양인지 알 수 없다. 그러므로 $`f`는 _모든_ 자식 $`c`에 대해 $`T(c)`를 올바르게 대신해야 한다. 이 조건을 먼저 $`\mathrm{cancelPair}`에서 확인한다. $`c=T(d)`이면 $`\mathrm{cancelPair}(c)=d`이고, 보조정리 3.3과 대칭성이 $`d≈T(T(d))=T(c)`를 준다. $`c`가 그 밖이면 $`\mathrm{cancelPair}(c)=T(c)`이므로 반사성이다.

*정리 3.6 (국소 규칙의 보존).* 함수 $`f:\mathrm{Expr}→\mathrm{Expr}`가 모든 자식 $`c`에 대해 $`f(c)≈T(c)`를 만족하면, 모든 식 $`e`에 대해 $`\mathrm{walk}\ f\ e≈e`이다. 특히 $`\mathrm{opt}(e)≈e`이다.

_증명._ $`e`에 대한 구조적 귀납으로 $`P(e):\ \mathrm{walk}\ f\ e≈e`를 증명한다.

_경우 잎 ($`e=⟨m⟩` 또는 $`e=x`)._ $`\mathrm{walk}`가 잎을 그대로 돌려주므로 $`\mathrm{walk}\ f\ e=e`이고 반사성이다.

_경우 $`e=T(c)`._ 귀납가정은 $`\mathrm{walk}\ f\ c≈c`이다. 정의에 따라 $`\mathrm{walk}\ f\ (T(c))=f(\mathrm{walk}\ f\ c)`이다. 이 식을 두 걸음으로 $`T(c)`에 잇는다. 첫 걸음은 국소 법칙이다. 자식 자리에 $`\mathrm{walk}\ f\ c`를 넣으면 $`f(\mathrm{walk}\ f\ c)≈T(\mathrm{walk}\ f\ c)`이다. 둘째 걸음은 귀납가정을 전치 안으로 옮기는 것이다(합동 사실 ⓐ). $`T(\mathrm{walk}\ f\ c)≈T(c)`이다. 두 걸음을 추이성으로 이으면 다음 사슬이 된다.

$$`\begin{gathered}\mathrm{walk}\ f\ (T(c))\;=\;f(\mathrm{walk}\ f\ c)\;≈\;T(\mathrm{walk}\ f\ c)\;≈\;T(c)\end{gathered}`

둘째 걸음은 정리 3.4의 InT 경우와 같은 합동 논증이다.

_경우 $`e=l+r`._ 귀납가정이 둘 있다. $`\mathrm{walk}\ f\ l≈l`과 $`\mathrm{walk}\ f\ r≈r`이다. 정의에 따라 $`\mathrm{walk}\ f\ (l+r)=(\mathrm{walk}\ f\ l)+(\mathrm{walk}\ f\ r)`이다. 왼쪽 귀납가정에 (ⓑ)를 쓰면 이 식은 $`l+(\mathrm{walk}\ f\ r)`와 동치이고, 오른쪽 귀납가정에 (ⓒ)를 쓰면 이는 다시 $`l+r`과 동치이다. InL·InR 경우의 논증과 같다.

끝으로 $`f=\mathrm{cancelPair}`이면 위의 확인이 국소 법칙의 가정을 채우므로 $`\mathrm{opt}(e)≈e`이다. □

귀납가정이 어디서 나와 어디에 쓰이는지를 표로 정리하면 증명의 구조가 한눈에 보인다.

:::table +header
*
  * 현재 마디
  * 귀납가정으로 받는 것
  * 쓰는 자리
*
  * 리터럴, 변수
  * 없음
  * 정의가 곧바로 계산된다.
*
  * $`T(c)`
  * $`\mathrm{walk}\ f\ c≈c`
  * 국소 법칙의 인자는 $`\mathrm{walk}\ f\ c`이고, 귀납가정은 전치 안(합동 ⓐ)에서 쓴다.
*
  * $`l+r`
  * $`\mathrm{walk}\ f\ l≈l`과 $`\mathrm{walk}\ f\ r≈r`
  * 왼쪽은 합동 ⓑ, 오른쪽은 합동 ⓒ에서 쓴다.
:::

장 첫머리의 두 입력에서 이 정리가 무엇을 보장하는지 확인해 보자. $`\mathrm{opt}(E)=x+⟨B⟩`이므로 정리는 $`E≈x+⟨B⟩`를 보장한다. 이는 $`ρ_A`에서 값 $`S`를, $`ρ_D`에서 오류 $`\mathrm{mismatch}(3×1,\,2×3)`을 두 식이 똑같이 낸다는 뜻이다. 도입의 표 두 열을 모든 환경으로 일반화한 것이다.

Lean 증명은 같은 네 경우를 `induction e with`로 나눈다. 다만 먼저 환경을 하나 고정한 형태로 증명한다. `walk_value`는 환경 `ρ`와 국소 법칙을 이 환경에서만 요구한다. 잎 두 가지는 `rfl`이다. 전치 가지의 목표는 `eval ρ (walk f (.trans c)) = eval ρ (.trans c)`이므로, 정의를 펼친 모양 `eval ρ (f (walk f c)) = (eval ρ c).map transpose`로 `change`를 써서 다시 적는다. 그 뒤 `rw [law, ih]`의 첫 단계는 그 자리에 국소 법칙을 써서 `(eval ρ (walk f c)).map transpose`로 만들고, 둘째 단계는 귀납가정으로 자식의 결과를 `eval ρ c`로 바꾼다. 양변이 같아지면 `rw`가 증명을 닫는다. 덧셈 가지의 `ihL`, `ihR`는 왼쪽과 오른쪽 결과에 한 번씩 쓴다.

```lean (name := walk_value)
theorem walk_value {ρ : Env} (f : Expr → Expr)
    (law : ∀ c, eval ρ (f c) = (eval ρ c).map transpose) (e : Expr) :
    eval ρ (walk f e) = eval ρ e := by
  induction e with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    change eval ρ (f (walk f c)) = (eval ρ c).map transpose
    rw [law, ih]
  | add l r ihL ihR =>
    simp only [walk, eval]
    rw [ihL, ihR]
```

이 증명에는 걸리기 쉬운 곳이 두 군데 있다. 첫째는 `rw`가 정의를 스스로 펼치지 않는다는 점이다. `change` 없이 `rw [law]`를 쓰면 목표의 왼쪽이 `eval ρ (walk f c.trans)`이어서 패턴 `eval ρ (f ?c)`를 찾지 못한다. 순서도 중요하다. `change` 뒤에 `rw [ih]`를 먼저 쓰면 목표의 `eval ρ (f (walk f c))` 안에는 `eval ρ (walk f c)`가 없어서 실패한다. `walk f c`가 `f`의 인자로 숨어 있기 때문이다. 아래 조각은 이 두 실패를 `fail_if_success`로 고정한 것이다. 실제 오류는 각각 “Did not find an occurrence of the pattern `eval ρ (f ?c)`”와 “… `eval ρ (walk f c)`”다.

```lean (name := pitfall_rw)
example {ρ : Env} (f : Expr → Expr)
    (law : ∀ c, eval ρ (f c) = (eval ρ c).map transpose)
    (c : Expr) (ih : eval ρ (walk f c) = eval ρ c) :
    eval ρ (walk f (.trans c)) = eval ρ (.trans c) := by
  fail_if_success rw [law]
  change eval ρ (f (walk f c)) = (eval ρ c).map transpose
  fail_if_success rw [ih]
  rw [law, ih]
```

둘째는 정의 3.1이 `∀ ρ`를 포함한다는 점이다. `walk_value`처럼 환경을 고정해 증명한 정리를 그대로 `opt e ≈ e`에 쓰면, 목표가 `∀ ρ, …` 형태이므로 Lean이 “Type mismatch”를 보고한다. 오류의 둘째 줄이 `eval ?m.3 (walk cancelPair e) = eval ?m.3 e`처럼 환경을 모르는 상태로 나온다. 해결은 `fun ρ => …`로 환경을 하나 소개한 뒤 쓰는 것이다. 다음 조각의 `walk_equiv`가 이 포장이다. 국소 법칙 가정도 `∀ c, f c ≈ .trans c`로 읽히며 `law c ρ`가 `walk_value`가 요구하는 등식과 정의상 같다. `eval ρ (.trans c)`는 `(eval ρ c).map transpose`와 같기 때문이다. `cancelPair_equiv`는 앞에서 한 확인이다. `cancelPair`의 둘째 절이 전치가 아닌 모든 자식을 받으므로 `cases c`로 네 생성자를 나눠야 각 경우의 `cancelPair c`가 계산된다.

```lean (name := cancelPair_equiv)
theorem cancelPair_equiv (c : Expr) : cancelPair c ≈ .trans c := by
  cases c with
  | trans d => exact equiv_symm (trans_trans d)
  | lit m => exact equiv_refl _
  | var x => exact equiv_refl _
  | add l r => exact equiv_refl _
```

```lean (name := walk_equiv)
theorem walk_equiv (f : Expr → Expr) (law : ∀ c, f c ≈ .trans c) (e : Expr) :
    walk f e ≈ e :=
  fun ρ => walk_value f (fun c => law c ρ) e

theorem opt_equiv (e : Expr) : opt e ≈ e :=
  walk_equiv cancelPair cancelPair_equiv e
```

:::disclosure
Lean 4 형식화 · `Chapter03.opt_equiv`

동반 모듈 `ToyJaxBook.Core.Ch03`은 최적화기의 의미 보존을 `opt_equiv`로 증명한다. [전체 증명 보기](lean/Ch03.html#opt_equiv).
:::

이상이 마디 하나의 국소 법칙을 순회로 나무 전체에 올리고 다시 최적화기로 올리는 구조다. 같은 구조는 5장에서 다시 쓰인다. 최적화한 식을 번역해 실행해도 원래 식의 결과가 유지된다는 정리가 `opt_equiv`를 쓴다.

# 정말 없어졌는가
%%%
tag := "ch03-s6"
%%%

정리 3.6은 $`\mathrm{opt}`가 결과를 바꾸지 않는다고 말하지만 이중 전치가 사라졌다고는 말하지 않는다. 아무것도 하지 않는 변환도 같은 결론을 만족하기 때문이다. $`\mathrm{unchanged}(e)=e`는 모든 $`ρ`에서 결과가 같으니 정리 3.6의 결론을 만족한다. 식을 다시 조립하기만 하는 $`\mathrm{walk}\ T`도 있다. 이 순회는 전치마다 $`T`를 되붙이므로 국소 법칙 $`T(c)≈T(c)`를 만족하고, 정리 3.6이 $`\mathrm{walk}\ T\ e≈e`를 보장한다. 두 변환 모두 입력을 그대로 돌려준다. 정리 3.6만으로는 $`\mathrm{opt}`와 이들을 가를 수 없다. 이중 전치가 사라졌다는 주장은 보존과 다른 성질이므로 다른 정의와 다른 증명이 필요하다.

필요한 성질은 “출력의 어느 자리에도 전치 바로 아래에 전치가 없다”이다. 이 말은 식의 _모든_ 부분 트리에 대한 조건이다. 뿌리만 보면 $`⟨B⟩+T(T(x))`는 덧셈이어서 조건을 통과하지만, 오른쪽 자식 안에 쌍이 있다. 그래서 정의는 식의 구조를 따라 재귀한다.

*정의 3.7 (NoPair).* $`\mathrm{NoPair}(e)`는 다음 재귀로 정의한 명제다. 리터럴과 변수에서는 참이다. $`l+r`에서는 $`\mathrm{NoPair}(l)∧\mathrm{NoPair}(r)`이다. $`T(c)`에서는 $`c`가 전치로 시작하지 않고 $`\mathrm{NoPair}(c)`이다.

예를 들어 $`x+⟨B⟩`는 $`\mathrm{NoPair}`이고, $`T(x)+T(⟨B⟩)`도 두 전치가 각각 변수와 리터럴에 붙어 있어 $`\mathrm{NoPair}`이다. $`T(T(x))`는 $`c=T(x)`가 전치로 시작하므로 $`\mathrm{NoPair}`가 아니고, $`⟨B⟩+T(T(x))`는 오른쪽 자식에서 걸려 아니다. Lean에서는 ‘전치로 시작하지 않는다’를 보조 명제 `notTrans`로 쓰고, `Prop` 값을 돌려주는 재귀 함수로 `NoPair`를 정의한다. 패턴 하나가 생성자 하나에 대응하므로 규칙처럼 읽힌다. `notTrans`가 전치에서 `False`를 돌려주는 것이 ‘쌍이 있다’의 표현이다.

```lean (name := NoPair)
def notTrans : Expr → Prop
  | .trans _ => False
  | _ => True

def NoPair : Expr → Prop
  | .lit _ | .var _ => True
  | .add l r => NoPair l ∧ NoPair r
  | .trans e => notTrans e ∧ NoPair e
```

*정리 3.8 (출력 나무의 구조).* 모든 식 $`e`에 대해 $`\mathrm{NoPair}(\mathrm{opt}(e))`이다.

_증명._ 먼저 보조 사실을 하나 보인다. $`\mathrm{NoPair}(c)`이면 $`\mathrm{NoPair}(\mathrm{cancelPair}(c))`이다. $`c=T(d)`이면 $`\mathrm{cancelPair}(c)=d`이고, $`\mathrm{NoPair}(T(d))`의 둘째 성분이 $`\mathrm{NoPair}(d)`이다. $`c`가 전치가 아니면 $`\mathrm{cancelPair}(c)=T(c)`이다. 이때 $`c`는 전치로 시작하지 않고 가정이 $`\mathrm{NoPair}(c)`를 주므로 $`\mathrm{NoPair}(T(c))`이다.

이제 $`e`에 대한 구조적 귀납이다. _경우 잎._ 참이다. _경우 $`e=T(c)`._ $`\mathrm{opt}(T(c))=\mathrm{cancelPair}(\mathrm{opt}(c))`이다. 귀납가정이 $`\mathrm{NoPair}(\mathrm{opt}(c))`를 주고, 보조 사실이 $`\mathrm{cancelPair}`를 씌워도 $`\mathrm{NoPair}`임을 준다. _경우 $`e=l+r`._ 두 귀납가정을 짝지으면 $`\mathrm{NoPair}(\mathrm{opt}(l)+\mathrm{opt}(r))`이다. □

이 증명에서 가장 많은 일을 하는 것은 보조 사실의 첫째 경우다. 접힌 자식 $`c'=\mathrm{opt}(c)`가 $`T(d)`이면 $`T(c')=T(T(d))`가 쌍이 되므로 $`\mathrm{cancelPair}`가 그 쌍을 지워 $`d`를 남긴다. 귀납가정이 $`c'`가 이미 $`\mathrm{NoPair}`라고 말하므로 $`d` 안에도 쌍이 없다. 나머지 경우에는 $`T(c')`를 붙여도 새 쌍이 생기지 않는다. 이 증명이 쓰는 것은 $`\mathrm{cancelPair}`의 두 경우뿐이어서, 이 보조 사실만으로는 의미 보존이 따라 나오지 않는다. 의미 보존은 정리 3.6이 따로 증명한다.

구체적인 식으로 확인하자. $`\mathrm{opt}(⟨B⟩+T(T(T(x))))`는 덧셈의 두 자식을 각각 접어 $`⟨B⟩+T(x)`이다. 오른쪽 자식이 $`T(x)`가 됨은 위 표에서 보았다. $`\mathrm{NoPair}(⟨B⟩+T(x))`는 정의에 따라 $`\mathrm{NoPair}(⟨B⟩)`와 $`\mathrm{NoPair}(T(x))`의 논리곱이다. 앞은 리터럴이어서 참이다. 뒤는 ‘$`x`가 전치로 시작하지 않는다’(변수이므로 참)와 $`\mathrm{NoPair}(x)`(참)의 논리곱이다. 반면 원래 식 $`⟨B⟩+T(T(T(x)))`는 오른쪽 자식에서 $`\mathrm{NoPair}(T(T(T(x))))`의 첫 성분 ‘$`T(T(x))`가 전치로 시작하지 않는다’가 거짓이어서 $`\mathrm{NoPair}`가 아니다. 정리 3.8은 이런 확인을 모든 식에 대해 한 번에 해 준다.

Lean 증명은 같은 구조다. `cancel_normal`의 `cases c`는 앞의 `cancelPair_equiv`와 같은 이유로 네 생성자를 나눈다. `h.2`는 `NoPair (.trans d)`의 둘째 성분을 꺼내고, `⟨True.intro, h⟩`는 `notTrans`가 참이고 `NoPair`가 성립한다는 쌍을 만든다.

```lean (name := cancel_normal)
theorem cancel_normal (c : Expr) (h : NoPair c) : NoPair (cancelPair c) := by
  cases c with
  | trans d => exact h.2
  | lit m => exact ⟨True.intro, h⟩
  | var x => exact ⟨True.intro, h⟩
  | add l r => exact ⟨True.intro, h⟩
```

```lean (name := opt_normal)
theorem opt_normal (e : Expr) : NoPair (opt e) := by
  induction e with
  | lit m => trivial
  | var x => trivial
  | trans c ih => exact cancel_normal _ ih
  | add l r ihL ihR => exact ⟨ihL, ihR⟩
```

이제 두 반례를 비교하자. ‘항등’이라는 말은 두 층에서 쓰이므로 먼저 구별해야 한다. 변환 _전체_가 항등일 수도 있고, 순회 $`\mathrm{walk}`에 넘기는 _국소 함수_가 항등일 수도 있다. 아래 표는 어느 변환이 어느 정리를 만족하고 어기는지를 모은 것이다.

:::table +header
*
  * 변환
  * 항등인 층
  * 정리 3.6(의미 보존)
  * 정리 3.8(NoPair)
*
  * $`\mathrm{unchanged}`, $`\mathrm{walk}\ T`
  * 변환 전체
  * 만족
  * 어긴다. $`T(T(x))`가 남는다.
*
  * $`\mathrm{walk}\ \mathrm{badDrop}`
  * 국소 함수 ($`\mathrm{badDrop}(c)=c`)
  * 어긴다. $`T(x)`가 $`x`가 된다.
  * 만족한다. 전치가 없다.
*
  * $`\mathrm{opt}`
  * 둘 다 아님
  * 만족
  * 만족
:::

첫째 줄의 변환은 의미를 지켰으나 구조가 없다. $`e=T(T(x))`에서 $`\mathrm{unchanged}(e)=e`이고, $`\mathrm{NoPair}(e)`의 첫 성분인 $`\mathrm{notTrans}(T(x))`가 거짓이다. 둘째 줄의 $`\mathrm{walk}\ \mathrm{badDrop}`은 구조를 갖추었으나 의미를 잃었다. 이 변환은 전치를 모두 지우므로 출력에 전치가 하나도 없고, 모든 식에서 $`\mathrm{NoPair}(\mathrm{walk}\ \mathrm{badDrop}\ e)`가 성립한다. 국소 함수로 보아도 $`\mathrm{NoPair}(c)`이면 $`\mathrm{NoPair}(\mathrm{badDrop}(c))`가 자명하다. 그 대신 정리 3.6의 _가정_을 어긴다. $`c=x`, $`ρ=ρ_A`이면 $`\mathrm{badDrop}(x)`의 값은 $`A`로 2×3이고 $`T(x)`의 값은 $`τ(A)`로 3×2이다. 모양이 다르므로 $`\mathrm{badDrop}(c)≈T(c)`가 모든 $`c`에서 성립하지는 않는다. 가정을 어긴 함수로는 결론도 깨진다. $`e=T(x)`에서 $`\mathrm{walk}\ \mathrm{badDrop}\ e=x`는 $`T(x)`와 같지 않다. 두 결함은 서로 다른 정리를 어기므로 서로 다른 증명이 필요하다.

```lean (name := unchanged)
def unchanged (e : Expr) : Expr := e

theorem unchanged_equiv (e : Expr) : unchanged e ≈ e := equiv_refl e

theorem unchanged_not_normal : ¬ NoPair (unchanged (.trans (.trans (.var "x")))) :=
  fun h => h.1
```

```lean (name := walk_trans_id)
theorem walk_trans_id (e : Expr) : walk Expr.trans e = e := by
  induction e with
  | lit m => rfl
  | var x => rfl
  | trans c ih => simp only [walk, ih]
  | add l r ihL ihR => simp only [walk, ihL, ihR]

theorem walk_trans_equiv (e : Expr) : walk Expr.trans e ≈ e :=
  walk_equiv Expr.trans (fun _ => equiv_refl _) e
```

```lean (name := badDrop)
def badDrop (c : Expr) : Expr := c
```

```lean (name := badDrop_law)
theorem badDrop_breaks_law : ¬ ∀ c, badDrop c ≈ .trans c := by
  intro h
  exact not_equiv_of_observe (ρ := ρA) (u := badDrop (.var "x")) (by decide)
    (h (.var "x"))

theorem walk_badDrop_unsound :
    ¬ walk badDrop (.trans (.var "x")) ≈ .trans (.var "x") :=
  not_equiv_of_observe (ρ := ρA) (u := walk badDrop (.trans (.var "x"))) (by decide)
```

```lean -show
#guard observe ρA (badDrop (.var "x")) == .ok ((2, 3), [[-2, -1, 0], [1, 2, 3]])
#guard observe ρA (.trans (.var "x")) == .ok ((3, 2), [[-2, 1], [-1, 2], [0, 3]])
```

```lean (name := badDrop_normal)
theorem badDrop_normal (e : Expr) : NoPair (walk badDrop e) := by
  induction e with
  | lit m => trivial
  | var x => trivial
  | trans c ih => exact ih
  | add l r ihL ihR => exact ⟨ihL, ihR⟩
```

`badDrop_normal`은 정리 3.8과 같은 모양의 귀납이지만, 전치 가지에서 `badDrop`이 인자를 그대로 돌려주므로 귀납가정이 곧 결론이다. `unchanged_not_normal`의 증명 `fun h => h.1`은 가정 `h : NoPair (T (T x))`의 첫 성분이 `notTrans (T x)`, 곧 `False`라는 사실을 그대로 쓴다. `badDrop_breaks_law`의 `not_equiv_of_observe`는 §3.1의 도구다.

한 가지 더 알아 둘 점이 있다. 전치 하나를 지우는 결함은 입력을 잘못 고르면 들키지 않는다. 대칭 정사각행렬 $`[[0,1],[1,2]]`에서는 $`\mathrm{badDrop}(x)`와 $`T(x)`가 같은 행렬이다. 비대칭 정사각행렬 $`[[0,1],[2,3]]`에서는 $`T(x)=[[0,2],[1,3]]`이어서 원소가 갈라진다. 2×3인 $`A`에서는 모양이 이미 갈린다. 반례를 찾는 일은 결함이 어느 성질에서 드러나는지를 아는 일이다. 구체적인 세 입력으로 이를 직접 시험해 보는 것이 연습 [C03-SYMMETRY](chapter-03/index.html#C03-SYMMETRY)다.

```lean
def symmetric : Matrix := ⟨2, 2, fun i j => Int.ofNat (i.val + j.val)⟩
def asymmetric : Matrix := ⟨2, 2, fun i j => Int.ofNat (2 * i.val + j.val)⟩

#guard observe (inputs symmetric symmetric) (badDrop (.var "x")) ==
  observe (inputs symmetric symmetric) (.trans (.var "x"))
#guard observe (inputs asymmetric asymmetric) (badDrop (.var "x")) !=
  observe (inputs asymmetric asymmetric) (.trans (.var "x"))
#guard observe (inputs asymmetric asymmetric) (.trans (.var "x")) ==
  .ok ((2, 2), [[0, 2], [1, 3]])
```

마지막으로 실용 보조정리 하나를 진술해 둔다. $`\mathrm{NoPair}(e)`이면 $`\mathrm{opt}(e)=e`이다. 이미 쌍이 없는 식은 $`\mathrm{opt}`가 건드리지 않는다는 뜻이다. 증명은 정리 3.8과 같은 구조적 귀납이며, 이 장은 증명을 쓰지 않고 과제 [C03-IDEMPOTENT](chapter-03/index.html#C03-IDEMPOTENT)로 보낸다. 이 보조정리와 정리 3.8을 합치면 $`\mathrm{opt}`의 멱등성이 나온다. $`\mathrm{opt}(e)`가 $`\mathrm{NoPair}`이므로 $`\mathrm{opt}(\mathrm{opt}(e))=\mathrm{opt}(e)`이다.

# 이상하지만 흥미로운 동치
%%%
tag := "ch03-s7"
%%%

_Hitchhiker’s Guide_ 10.1절은 정의가 극단에서 어떻게 동작하는지 보이려고 ‘기묘하지만 흥미로운’(bizarre but interesting) Hoare 삼중쌍 네 개를 늘어놓는다. 정의 3.1도 같은 방식으로 시험해 보자. 아래 네 진술의 참·거짓을 먼저 종이에 예측하고, 이유를 한 줄씩 적은 뒤에 읽자.

1. $`T(⟨B⟩+⟨D⟩)≈⟨B⟩+⟨D⟩`
1. $`x+⟨B⟩≈⟨B⟩+x`
1. $`T(x)+T(y)≈T(x+y)`
1. $`⟨Z_{0×3}⟩≈⟨Z_{0×0}⟩`　($`Z_{r×c}`는 $`r×c` 행렬이다. 행이 0개이므로 원소가 하나도 없다.)

*1은 참이다.* $`B`는 2×3, $`D`는 3×1이므로 $`⟨B⟩+⟨D⟩`는 어떤 환경에서도 $`\mathrm{mismatch}(2×3,\,3×1)`로 실패한다. 전치는 이 오류를 그대로 전달하므로 $`T(⟨B⟩+⟨D⟩)`도 같은 오류다. 두 식은 모든 $`ρ`에서 같은 결과를 낸다. 한 겹의 전치를 지우는 일반 규칙 $`T(d)⟶d`는 틀렸지만, 늘 실패하는 식에서는 우연히 성립한다. Lean에서는 양변이 정의를 펼치면 같은 식이므로 `rfl`이다.

```lean (name := strange1)
theorem strange1 :
    Expr.trans (.add (.lit B) (.lit D)) ≈ Expr.add (.lit B) (.lit D) :=
  fun _ => rfl
```

*2는 거짓이다.* §3.1에서 이미 보였다. $`x`의 값이 2×3인 환경에서는 두 식이 같은 합을 내지만, $`ρ_D`에서는 오류의 모양 쌍이 서로 뒤바뀐다. 값이 같다는 사실과 결과가 같다는 사실은 다르다.

*3은 거짓이다.* 반례부터 보자. $`ρ_A`에서 $`x=A`, $`y=D`이다. 왼쪽 $`T(x)+T(y)`에서는 $`T(A)`가 3×2이고 $`T(D)`가 1×3이어서 덧셈이 $`\mathrm{mismatch}(3×2,\,1×3)`으로 실패한다. 오른쪽 $`T(x+y)`에서는 안쪽 합 $`A+D`가 $`\mathrm{mismatch}(2×3,\,3×1)`로 실패하고 전치가 이 오류를 그대로 전달한다. 두 식이 모두 실패하는데 오류가 다르므로, 모든 환경에서의 동치는 거짓이다.

```lean (name := strange3)
def distLeft : Expr := .add (.trans (.var "x")) (.trans (.var "y"))
def distRight : Expr := .trans (.add (.var "x") (.var "y"))

theorem not_equiv_dist : ¬ distLeft ≈ distRight :=
  not_equiv_of_observe (ρ := ρA) (by decide)
```

그런데 이 반례가 어떤 입력에서나 나오는 것은 아니다. 입력에 따라 세 가지 일이 일어난다. 아래 표는 세 입력으로 요약한다.

:::table +header
*
  * 입력 ($`x`, $`y`)
  * $`T(x)+T(y)`
  * $`T(x+y)`
  * 결과
*
  * $`A`, $`B` (둘 다 2×3)
  * 성공, $`[[−1,2],[0,3],[1,4]]`
  * 성공, $`[[−1,2],[0,3],[1,4]]`
  * 같은 값
*
  * 2×2, 3×3
  * $`\mathrm{mismatch}(2×2,\,3×3)`
  * $`\mathrm{mismatch}(2×2,\,3×3)`
  * 같은 오류
*
  * $`A`, $`D`
  * $`\mathrm{mismatch}(3×2,\,1×3)`
  * $`\mathrm{mismatch}(2×3,\,3×1)`
  * 다른 오류
:::

_모양이 같을 때는 같은 값으로 성공한다._ $`A`와 $`B`를 보자. $`τ(A)=[[−2,1],[−1,2],[0,3]]`이고 $`τ(B)`는 3×2의 모든 원소가 1이다. 둘의 합은 $`[[−1,2],[0,3],[1,4]]`이고, 이는 $`T(A+B)=τ(S)`와 같다. 이를 일반 모양으로 옮기자. $`x`와 $`y`의 값이 모두 $`r×c`이면 두 식 모두 성공한다. 왼쪽은 $`τ(x)`와 $`τ(y)`가 모두 $`c×r`이어서 덧셈이 성공하고 $`c×r`을 낸다. 오른쪽은 $`x+y`가 $`r×c`이고 그 전치가 $`c×r`이다. 두 모양이 같으니 원소를 보면 된다. 유효한 좌표 $`0≤i<c`, $`0≤j<r`마다 왼쪽은 $`τ(x)[i,j]+τ(y)[i,j]=x[j,i]+y[j,i]`이고, 오른쪽은 $`τ(x+y)[i,j]=(x+y)[j,i]=x[j,i]+y[j,i]`이다. 두 값이 같다. 축 하나가 0이면 확인할 좌표가 없지만, 모양이 같으므로 두 값은 여전히 같다.

_모양이 다르면 둘 다 실패한다._ 전치는 행과 열을 맞바꾸는 일대일 대응이므로 $`x`와 $`y`의 모양이 다르면 $`τ(x)`와 $`τ(y)`의 모양도 다르다. 그래서 왼쪽 덧셈이 실패하고, 오른쪽의 안쪽 합 $`x+y`도 실패한다. 오류를 적어 보자. $`x`의 모양을 $`p=(r,c)`, $`y`의 모양을 $`q`라 하고 $`p^{⊤}=(c,r)`이라 쓴다. 왼쪽은 $`\mathrm{mismatch}(p^{⊤},q^{⊤})`로, 오른쪽은 $`\mathrm{mismatch}(p,q)`로 실패한다. 두 식 모두 왼쪽 피연산자의 모양이 앞에 오는 순서는 같고, 각 모양의 행과 열만 서로 바뀌어 있다. $`A`와 $`D`에서는 $`p=(2,3)`, $`q=(3,1)`이므로 왼쪽이 $`((3,2),(1,3))`, 오른쪽이 $`((2,3),(3,1))`이다.

_그래도 같은 오류가 나는 경우가 있다._ $`p^{⊤}=p`이고 $`q^{⊤}=q`이면, 곧 두 입력의 모양이 각자 정사각형이면 두 오류가 같다. 표의 둘째 줄이 그 예로, 2×2와 3×3에서는 양쪽 모두 $`\mathrm{mismatch}(2×2,\,3×3)`이다. 정사각형이 아닌 입력이 하나라도 있으면 오류가 다르다.

```lean
def sq2 : Matrix := ⟨2, 2, fun _ _ => 1⟩
def sq3 : Matrix := ⟨3, 3, fun _ _ => 1⟩

#guard observe (inputs sq2 sq3) distLeft == .error (.shapeMismatch (2, 2) (3, 3))
#guard observe (inputs sq2 sq3) distRight == .error (.shapeMismatch (2, 2) (3, 3))
#guard observe ρA distLeft == .error (.shapeMismatch (3, 2) (1, 3))
#guard observe ρA distRight == .error (.shapeMismatch (2, 3) (3, 1))
#guard observe (inputs A B) distLeft == observe (inputs A B) distRight
#guard observe (inputs A B) distRight == .ok ((3, 2), [[-1, 2], [0, 3], [1, 4]])
```

결론은 이렇다. 성공하는 입력에서는 두 식이 같은 값을 내지만, 실패하는 입력에서는 오류가 같지 않은 환경이 있고 하나만 있어도 동치는 거짓이다. 그럴듯한 ‘전치 분배’ 최적화는 정의 3.1 아래에서 정당화되지 않는다. 값이 같아도 오류가 어느 모양으로 보고되는지까지 약속하기 때문이다.

*4는 거짓이다.* 행이 0개이면 원소가 하나도 없지만 열의 수는 값의 일부다. `toRows`만 출력하면 두 행렬 모두 빈 목록으로 보여 같은 값처럼 읽힌다. 그러나 정의 3.1이 비교하는 것은 두 축과 원소 함수 전체이고, 두 모양이 다르다(열의 수가 3과 0이다). 문맥에서도 구별된다. $`⟨Z_{0×3}⟩+⟨Z_{0×3}⟩`는 두 축이 같아 $`0×3` 행렬로 성공하지만, $`⟨Z_{0×3}⟩+⟨Z_{0×0}⟩`는 열의 수 $`3≠0`이어서 $`\mathrm{mismatch}(0×3,\,0×0)`로 실패한다. 값이 비어 있어도 모양은 덧셈의 성공을 정한다.

```lean (name := zeroRows)
def Z03 : Matrix := ⟨0, 3, fun i _ => i.elim0⟩
def Z00 : Matrix := ⟨0, 0, fun i _ => i.elim0⟩

theorem not_equiv_zero : ¬ Expr.lit Z03 ≈ Expr.lit Z00 :=
  not_equiv_of_observe (ρ := ρA) (by decide)
```

```lean -show
example : Chapter03.swapExpr = Chapter02.swapExpr := rfl
example : Chapter03.Z03 = Chapter02.Z03 := rfl
example : Chapter03.Z00 = Chapter02.Z00 := rfl

#guard toRows Z03 == toRows Z00
#guard observe ρA (.add (.lit Z03) (.lit Z03)) == .ok ((0, 3), [])
#guard observe ρA (.add (.lit Z03) (.lit Z00)) == .error (.shapeMismatch (0, 3) (0, 0))
```

네 진술에서 얻는 교훈은 정의 3.1이 값만 비교하는 관계가 아니라는 점이다. 오류의 존재와 그 오류가 가리키는 모양의 순서, 빈 행렬의 모양까지 비교한다. 이 엄격함은 책이 처음에 던진 질문이 요구하는 “첫 오류까지 같다”와 같은 강도다.

# 한계와 다음 장
%%%
tag := "ch03-s8"
%%%

$`≈`는 최종 결과만 본다. 계산이 몇 번의 덧셈을 했는지, 중간에 어떤 행렬이 만들어졌는지, 값이 메모리의 어디에 놓였는지는 말하지 않는다. 그래서 이 장의 결론은 “$`\mathrm{opt}(e)`가 더 빠르다”가 아니다. 이중 전치를 제거하면 대개 계산이 줄어든다고 기대할 수 있지만, 그 주장을 증명하려면 별도의 비용 모형이 필요하다. 정리 3.8의 $`\mathrm{NoPair}`도 인접한 쌍이 없다는 것까지만 보장하고 전치의 최소 개수는 말하지 않는다. 예컨대 $`T(x)+T(y)`는 전치가 둘이지만 이 장의 규칙에서 멈춘다. 멈추는 직접 이유는 인접한 쌍이 없다는 것이다. 실제로 $`\mathrm{opt}(T(x)+T(y))`는 입력과 같다. 전치 하나로 줄인 $`T(x+y)`는 별개의 문제다. §3.7의 셋째 진술이 두 식이 동치가 아님을 보이므로, 분배 규칙은 쌍 제거 규칙처럼 건전한 규칙으로 더할 수 없다.

```lean
example : opt distLeft = distLeft := rfl
```

이 장이 다루지 않는 것도 분명히 해 둔다. 첫째는 일반 재작성 체계의 합류성과 종료성이다. 한 걸음 뒤의 결과는 이미 $`T(T(x))+T(T(y))`에서 두 가지로 갈린다. 이 식에서는 두 길이 모두 두 걸음 뒤에 $`x+y`에 이르지만, 이는 이 규칙 하나에서 우연히 맞는 사실이다. 갈라진 길이 늘 다시 만난다는 합류성은 일반적으로 증명이 필요한 성질이고, 그 방법은 Baader와 Nipkow의 _Term Rewriting and All That_이 다룬다. 이 규칙의 종료성은 쉽다. Pair가 노드를 두 개 줄이므로 규칙을 쓸 수 있는 횟수가 식의 크기를 넘지 못한다. 그러나 일반 정리의 증명은 이 과정의 범위를 넘는다. 둘째는 문맥의 일반화다. 이 장의 문맥 $`C`는 구멍이 하나뿐이다. 구멍이 둘인 문맥이나 환경까지 바꾸는 문맥은 이 책이 필요로 하지 않는다.

마지막으로 다음 장과 이어 보자. 접은 식 $`x+⟨B⟩`를 한 번에 한 칸씩 읽는 기계가 실행한다고 상상해 보자. 뿌리의 덧셈을 하려면 $`x`의 값과 $`B`가 동시에 필요하다. 그런데 기계는 명령을 한 줄씩만 읽으므로 $`x`를 먼저 읽은 뒤 $`B`를 읽는 동안 $`x`의 값을 어딘가에 보관해야 한다. 그 보관 장소를 기계의 스택으로 정하고 스택 위에서 명령이 값을 읽고 쓰는 규칙을 세우는 것이 4장이다. 이 장이 남긴 정리 3.6은 5장에서 최적화한 식의 코드를 실행해도 소스의 값과 첫 오류가 유지된다는 정리 5.3의 증명에서 한 단계를 맡는다.

# 이 장에서 새로 소개한 Lean 구성 요소
%%%
tag := "ch03-s9"
%%%

_Hitchhiker’s Guide_ 6.8절처럼 종류별로 이름과 한 줄 설명만 적는다. 앞의 두 장에서 쓴 구성 요소는 다시 설명하지 않는다. 1장의 데이터 타입 `inductive`, 패턴 매칭 재귀, `abbrev`, `rw`와 2장의 귀납 술어, `induction … with`, `cases`, `cases h : … with`, `by_cases`, `simp only`, `exact`, `intro`, 논리 기호 `∀`·`↔`·`∧`·`∃`, 투영 `.1`·`.2`, 존재 증거 `⟨R, h⟩`, `▸`가 그것이다.

:::table +header
*
  * 종류
  * 이름
  * 한 줄 설명
*
  * 선언
  * `instance : HasEquiv Expr`
  * 코어의 `HasEquiv` 클래스에 `Equiv`를 연결해 표기 `≈`를 쓴다.
*
  * 선언
  * `Prop` 값 재귀 정의
  * 패턴 매칭으로 명제를 정의한다(`NoPair`, `notTrans`). `True`, `False`, `∧`를 쓴다.
*
  * 전술
  * `change`
  * 목표를 정의상 같은 모양으로 다시 적는다. 정의를 펼치지 않는 `rw` 앞에 쓴다.
*
  * 전술
  * `cases eval ρ d with`
  * 계산된 값의 결과로 경우를 나눈다. 목표 안의 같은 식이 모두 바뀐다.
*
  * 전술
  * `nomatch h`
  * 어떤 생성자와도 맞지 않는 가정에서 경우 없이 모순을 이끈다.
*
  * 전술
  * `decide`, `unfold`, `fail_if_success`
  * 결정 가능한 명제를 계산으로 확인하고, 정의를 펼치고, 실패가 기대인 전술을 고정한다.
*
  * 정의와 정리
  * `Except.map`
  * 성공한 값에만 함수를 적용하고 오류는 그대로 둔다. 전치의 평가 등식이다.
*
  * 정의와 정리
  * `∨`, `.inl`, `.inr`
  * 선언 명제. `rewrites_trans_inv`의 진술이 쓴다. `.inl`, `.inr`은 `∨`의 어느 쪽인지 고른다.
*
  * 명령
  * `#print axioms`
  * 정리가 기대는 공리를 보여 준다.
:::

앞 장의 도구를 넓혀 쓰는 곳도 있다. 2장의 `∧` 증거와 투영은 이 장에서 `Prop` 값 재귀 정의의 증거로 쓰인다(`⟨True.intro, h⟩`, `h.1`, `h.2`). 2장의 존재 증거 `⟨R, h⟩`는 `rewrites_trans_inv`에서 증인과 증거를 여럿 담은 `⟨w, h₁, h₂⟩`로 넓어진다. 구멍 있는 문맥 `Ctx`와 `plug`는 1장의 데이터 타입과 패턴 매칭 재귀로 만든 이 장의 정의다.

이 표는 본문에 실린 코드가 처음 쓰는 것만 담았다. §3.4에 접어 둔 두 증명은 `constructor`(`↔`를 두 방향으로 가름), `obtain`과 `rintro`(존재 명제와 곱을 풀고 대입), `rcases`(`∨`와 `∃`를 한 번에 가르고 풂)를 쓰며, 각 접기의 첫 문단에 역할을 적었다. 존재 명제와 선언 명제를 _해체_하는 도구가 이들이다.

마지막 명령으로 이 장의 두 중심 정리가 어떤 공리에 기대는지 확인한다. 아래 세 줄은 정리 3.4, 정리 3.6의 따름, 정리 3.8에 해당한다.

```lean (name := axioms)
#print axioms Rewrites.sound
#print axioms opt_equiv
#print axioms opt_normal
```

```leanOutput axioms
'Chapter03.Rewrites.sound' depends on axioms: [propext, Quot.sound]
```

```leanOutput axioms
'Chapter03.opt_equiv' depends on axioms: [propext]
```

```leanOutput axioms
'Chapter03.opt_normal' depends on axioms: [propext]
```

출력은 `Rewrites.sound`가 `propext`와 `Quot.sound`에, `opt_equiv`와 `opt_normal`이 `propext`에만 기댄다고 보고한다. 모두 Lean 코어의 표준 공리다(명제 외연성과 함수 외연성에서 온다). 증명에 `sorry`가 남아 있으면 이 목록에 `sorryAx`가 나타난다.

이 장의 연습 문제는 [연습](chapter-03/index.html#ch03-exercises)과 [과제](chapter-03/index.html#ch03-homework) 절에 있다.

# 연습
%%%
tag := "ch03-exercises"
number := false
%%%

본문의 정의를 바로 써 보는 손계산·반례·짧은 Lean 증명이다. 풀기 전에 종이에 먼저 적어 보자. 시작 파일을 복사하고 검사기를 실행하는 방법은 [1장 연습](chapter-01/index.html#ch01-exercises) 머리의 안내와 같다.

## C03-APPLY · 손으로 적용하기
%%%
tag := "C03-APPLY"
%%%

네 번 전치한 $`T(T(T(T(x))))`와 $`T(x)+T(⟨B⟩)`에 규칙과 $`\mathrm{opt}`를 손으로 적용한다. 먼저 종이에서 $`\mathrm{opt}`의 결과 식을 구하고, Lean이 같은 답을 내는지 확인하라. 시작 파일은 두 식을 `four`와 `mixed`로 정의한다.

1. `opt four`는 어떤 식인가? 두 쌍이 모두 사라졌는가? 답을 `ex1aAnswer`에 적고 `ex1a`를 증명한다.
1. `four`에서 $`x`까지 가는 규칙의 열을 쓴다. 규칙을 두 번 쓴다(`ex1b`).
1. `mixed`에는 지울 쌍이 없다. 그것을 `NoPair`로 확인하고(`ex1c`) `opt mixed = mixed`를 보인다(`ex1d`).

```
cp -n exercises/03/C03-APPLY.lean MyC03Apply.lean
python3 check_exercise.py C03-APPLY MyC03Apply.lean
```

[풀이](chapter-03/index.html#sol-C03-APPLY)

:::disclosure
힌트 · 안쪽부터 접기

$`\mathrm{opt}`는 자식을 먼저 접는다. 맨 안쪽의 $`T(x)`부터 $`\mathrm{cancelPair}`를 한 번씩 적용해 표로 적어 보자.
:::

## C03-CONTEXT · 문맥으로 읽기
%%%
tag := "C03-CONTEXT"
%%%

§3.2는 규칙 유도를 문맥 $`C`와 식 $`d`의 쌍으로 읽는다. 본문의 예와 다른 두 식에서 직접 쌍을 구한다.

1. $`T(⟨B⟩+T(T(x)))`에서 지우는 쌍은 덧셈의 오른쪽 피연산자 안에 있고, 그 덧셈 전체가 전치 한 겹 아래에 있다. 문맥 `ctxN`과 식 `dN`을 정하고(`ex2a`) 같은 판단의 유도 항도 쓴다(`ex2a_rewrites`).
1. $`T(T(y))+T(T(T(x)))`에는 규칙을 적용할 위치가 셋이다. 위치마다 문맥과 식의 쌍(`ctxL`과 `dL`, `ctxR`과 `dR`, `ctxI`와 `dI`)을 쓰고(`ex2b`), 한 걸음 뒤의 식이 몇 가지인지 센다. 오른쪽의 두 위치는 같은 식을 내고(`ex2b_same`), 왼쪽 위치는 다른 식을 낸다(`ex2b_differ`).
1. $`T(x)+T(y)`는 어떤 식으로도 더 고칠 수 없다. 이를 역전 규칙으로 보인다(`ex2c`).

```
cp -n exercises/03/C03-CONTEXT.lean MyC03Context.lean
python3 check_exercise.py C03-CONTEXT MyC03Context.lean
```

[풀이](chapter-03/index.html#sol-C03-CONTEXT)

:::disclosure
힌트 1 · 뿌리에서 구멍까지

문맥은 뿌리에서 구멍까지 내려가는 길이다. $`T(⟨B⟩+T(T(x)))`에서는 전치 한 겹, 덧셈의 오른쪽, 그리고 구멍 순서로 내려간다.
:::

:::disclosure
힌트 2 · 역전 규칙 두 번

`intro h`로 가정을 받는다(`v`는 이미 정리의 인자다). 첫 `cases h`는 왼쪽 변의 뿌리가 덧셈이어서 `pair`를 배제하고 `inL`·`inR`만 남긴다. 안쪽에서 한 번 더 `cases`하면 $`T(x)`나 $`T(y)`의 자식이 변수여서 `pair`가 배제된다.
:::

## C03-PROBE · 결함을 드러내는 입력
%%%
tag := "C03-PROBE"
%%%

후보 `dupLeft`는 덧셈의 오른쪽 자리에 왼쪽 식을 복제한다. 덧셈 $`x+y`에서 이 결함이 값의 원소 차이로, 또 오류의 소멸로 드러나는 $`y`를 각각 고른다. $`x`는 항상 $`A`다. 시작 파일의 `trial y`는 원래 식과 `dupLeft`의 결과를 같은 환경에서 관찰한 쌍이다.

```
def dupLeft : Expr → Expr
  | .add l _ => .add l l
  | e => e
```

1. 원래 식과 `dupLeft`의 결과가 같은 모양이지만 원소가 다르게 성공하는 `sameShapeY`를 고른다. 두 결과의 행을 종이에 적은 뒤 `ex3a`를 증명한다.
1. 원래 식은 오류를 내는데 `dupLeft`의 결과는 성공하는 `badShapeY`를 고른다(`ex3b`). $`y` 자체는 평가에 성공한다. 오류는 두 값을 받은 덧셈의 모양 검사에서 나온다.

```
cp -n exercises/03/C03-PROBE.lean MyC03Probe.lean
python3 check_exercise.py C03-PROBE MyC03Probe.lean
```

[풀이](chapter-03/index.html#sol-C03-PROBE)

:::disclosure
힌트 · 두 후보가 계산하는 식

`dupLeft`를 적용한 식은 $`x+x`다. $`A+y`와 $`A+A`는 언제 같은 모양으로 성공하고, 언제 한쪽만 성공하는가?
:::

## C03-SYMMETRY · 대칭과 비대칭
%%%
tag := "C03-SYMMETRY"
%%%

1. 전치를 전부 지우는 `badDrop`을 $`x`에 적용한 결과가 $`T(x)`와 같아 보이는 정사각행렬 `blindM`과, 원소에서 갈라지는 정사각행렬 `sharpM`을 고른다(`ex4a_blind`, `ex4a_sharp`).
1. §3.7의 셋째 진술을 다른 입력에서 재현한다. $`x`에 `xs`를, $`y`에 `ys`를 넣었을 때 $`T(x)+T(y)`와 $`T(x+y)`가 서로 다른 모양 쌍으로 실패하도록 `xs`, `ys`를 고른다(`ex4b`). 두 모양이 모두 정사각형이면 안 된다. 이유를 본문 §3.7에서 찾아 적어 보자.

```
cp -n exercises/03/C03-SYMMETRY.lean MyC03Symmetry.lean
python3 check_exercise.py C03-SYMMETRY MyC03Symmetry.lean
```

[풀이](chapter-03/index.html#sol-C03-SYMMETRY)

:::disclosure
힌트 1 · 대각선에 대해 대칭

정사각행렬 $`m`에서 $`τ(m)=m`이려면 모든 좌표에서 $`m[i,j]=m[j,i]`여야 한다. `sharpM`에는 $`(0,1)`과 $`(1,0)`에 서로 다른 수를 넣자.
:::

:::disclosure
힌트 2 · 다른 오류가 나는 줄

§3.7의 표에서 두 식이 다른 오류를 내는 줄을 보라. 그 줄의 두 입력은 어떤 모양인가?
:::

# 과제
%%%
tag := "ch03-homework"
number := false
%%%

언어와 규칙을 넓히는 과제다. 시작 파일을 복사하고 검사하는 방법은 연습과 같다.

과제 [C03-SCALE](chapter-03/index.html#C03-SCALE)과 5장의 과제는 2장의 확장 언어 `SExpr` 위의 순회를 함께 쓴다. `SExpr`는 정수 배율 $`a`를 가진 스칼라곱 $`a·e`를 더한 언어이고, 아래 세 정의는 $`\mathrm{walk}`, $`\mathrm{cancelPair}`, $`\mathrm{opt}`에 스칼라곱 가지 하나를 더한 것이다. 스칼라곱 가지는 자식만 접고 배율은 그대로 둔다.

```lean
def swalk (f : SExpr → SExpr) : SExpr → SExpr
  | .lit m => .lit m
  | .var x => .var x
  | .trans e => f (swalk f e)
  | .add l r => .add (swalk f l) (swalk f r)
  | .scale a e => .scale a (swalk f e)

def scancel : SExpr → SExpr
  | .trans d => d
  | c => .trans c

def sopt (e : SExpr) : SExpr := swalk scancel e
```

## C03-LITERAL · 리터럴 접기
%%%
tag := "C03-LITERAL"
%%%

규칙에 $`T(⟨m⟩)⟶⟨τ(m)⟩`를 더한다. 새 판단 `Rewrites₂`는 `Rewrites`의 네 규칙에 `lit`을 더한 것이다.

1. 정리 3.4의 새 가지를 증명한다(`Rewrites₂.sound`의 `lit` 가지).
1. 본문의 `walk_equiv`를 재사용해 리터럴까지 접는 순회 `walk foldLiteral`의 보존을 얻는다. 어느 자식에서 `walk_equiv`의 가정 `∀ c, f c ≈ T(c)`가 처음으로 새 증명을 요구하는지 `foldLiteral_equiv`의 경우 나눔에서 찾아라.
1. $`T(⟨B⟩)`에 $`\mathrm{opt}`는 아무것도 하지 않지만 `walk foldLiteral`은 계산한다. 결과를 `foldedB`에 적어라(`foldedB_spec`).

```
cp -n exercises/03/C03-LITERAL.lean MyC03Literal.lean
python3 check_exercise.py C03-LITERAL MyC03Literal.lean
```

[풀이](chapter-03/index.html#sol-C03-LITERAL)

:::disclosure
힌트 · 리터럴 하나의 전치

`eval ρ (.trans (.lit m))`와 `eval ρ (.lit (transpose m))`를 각각 펼쳐 보자. 둘 다 같은 `Except.ok` 값이다.
:::

## C03-IDEMPOTENT · 고정점과 멱등성
%%%
tag := "C03-IDEMPOTENT"
%%%

§3.6 끝에서 진술한 실용 보조정리를 증명하고, 정리 3.8과 합쳐 멱등성을 얻는다.

1. $`\mathrm{NoPair}(e)`이면 $`\mathrm{opt}(e)=e`이다(`opt_fixed`).
1. 이 사실과 정리 3.8로 $`\mathrm{opt}(\mathrm{opt}(e))=\mathrm{opt}(e)`를 얻는다(`opt_idem`).

```
cp -n exercises/03/C03-IDEMPOTENT.lean MyC03Idempotent.lean
python3 check_exercise.py C03-IDEMPOTENT MyC03Idempotent.lean
```

[풀이](chapter-03/index.html#sol-C03-IDEMPOTENT)

:::disclosure
힌트 · 전치 가지

`simp only [opt, walk] at *`로 `opt`를 펼치고 귀납가정을 쓰면 목표는 `cancelPair c = .trans c`가 된다. `h.1`이 $`c`가 전치로 시작하지 않는다고 말하므로 `cases c`로 나눈다.
:::

## C03-REACH · `opt e`는 규칙으로 도달
%%%
tag := "C03-REACH"
%%%

`Steps`는 `Rewrites`를 0번 이상 쓴 것이다. 시작 파일은 보조정리 세 개 `steps_append`, `steps_congrT`, `steps_congrAdd`를 준다. 이를 써서 $`\mathrm{opt}(e)`가 $`e`에서 규칙 유한 번으로 얻어짐을 증명한다(`opt_steps`). 심화 과제다.

```
cp -n exercises/03/C03-REACH.lean MyC03Reach.lean
python3 check_exercise.py C03-REACH MyC03Reach.lean
```

[풀이](chapter-03/index.html#sol-C03-REACH)

:::disclosure
힌트 · 전치 가지를 두 단계로

먼저 귀납가정을 전치 안으로 옮겨 $`T(c)⟶^{*}T(\mathrm{opt}(c))`를 얻는다. 그다음 `cases hc : opt c`로 $`\mathrm{cancelPair}`가 쌍을 지우는 경우와 $`T`를 되붙이는 경우를 나눈다.
:::

## C03-WRAP · 변수마다 전치 두 개
%%%
tag := "C03-WRAP"
%%%

`wrapVars`는 모든 변수 잎을 $`T(T(x))`로 바꾼다.

1. `Steps`로 원래 식에 돌아옴을 보인다(`wrap_steps`). 시작 파일은 [C03-REACH](chapter-03/index.html#C03-REACH)의 두 보조정리와 같은 내용인 `steps_trans_congr`, `steps_add_congr`를 준다.
1. 의미 동치 `wrap_equiv`는 그 결과로 따라 나온다. 규칙의 말로는 무엇이 일어났는지 한 문장으로 적어라.

```
cp -n exercises/03/C03-WRAP.lean MyC03Wrap.lean
python3 check_exercise.py C03-WRAP MyC03Wrap.lean
```

[풀이](chapter-03/index.html#sol-C03-WRAP)

:::disclosure
힌트 · 변수 가지

변수 가지에서는 Pair를 한 번 쓰는 열 `.step (.pair _) (.refl _)`이면 된다. 나머지 가지는 주어진 보조정리에 귀납가정을 넣는다.
:::

## C03-SCALE · 스칼라곱
%%%
tag := "C03-SCALE"
%%%

이어 푸는 독자를 위한 과제다. 스칼라곱 언어 `SExpr`와 평가 `seval`은 2장이, 행렬 연산 `scaleMatrix`는 1장이 정의한다. 이 과제는 위의 공용 정의 `swalk`, `scancel`을 쓴다.

1. `swalk_value`의 새 가지를 증명한다.
1. `SNoPair`의 `scale` 절을 완성한다. $`T(a·e)`의 $`T`와 $`e` 사이에 `scale`이 끼어 있을 때 규칙 Pair가 적용되는지를 따져 보자. 절을 정하고 나면 `sopt_normal`의 새 가지와 `scale_not_normal`을 증명한다.
1. $`x`의 모양이 2×3인 환경에서 $`0·(x+⟨B⟩)`는 2×3 영행렬 `Z23`을 내므로 상수 `⟨Z23⟩`과 값이 같다($`A`와 $`B`로 손으로 확인하라). 그러나 $`x=D`에서는 같지 않다. 후자를 증명한다(`zero_const_not_equiv`).

```
cp -n exercises/03/C03-SCALE.lean MyC03Scale.lean
python3 check_exercise.py C03-SCALE MyC03Scale.lean
```

[풀이](chapter-03/index.html#sol-C03-SCALE)

:::disclosure
힌트 · 환경 하나로 충분하다

가정 `h`를 `ρD`에 적용한다. 왼쪽 식의 결과가 오류라는 등식은 `rfl`로 증명되고, 그 등식으로 바꿔 쓰면 오류와 `ok`가 같다는 가정이 남는다.
:::

# 풀이
%%%
tag := "ch03-solutions"
number := false
%%%

## C03-APPLY · 손으로 적용하기
%%%
tag := "sol-C03-APPLY"
%%%

$`\mathrm{opt}`는 안쪽부터 접는다. $`\mathrm{cancelPair}(x)=T(x)`, 그 위에서 $`\mathrm{cancelPair}(T(x))=x`, 다시 $`T(x)`, 마지막에 $`x`다. 네 겹은 두 쌍이므로 둘 다 사라지고 $`x`가 남는다. 규칙의 열로는 뿌리에서 Pair를 두 번 쓴다. 첫 걸음은 $`d=T(T(x))`로 네 겹을 두 겹으로 줄이고, 둘째 걸음은 $`d=x`다.

$`T(x)+T(⟨B⟩)`의 두 전치는 각각 잎 $`x`와 $`⟨B⟩`에 한 겹씩만 붙어 있다. `NoPair`의 전치 절은 “자식이 전치로 시작하지 않는다”인데 두 자식은 변수와 리터럴이다. 따라서 $`\mathrm{cancelPair}`가 두 번 모두 $`T`를 되붙여 `opt mixed = mixed`이다. $`T(x)+T(y)`처럼 전치가 낱개로 흩어진 식은 이 장의 규칙으로 줄지 않는다.

```lean -keep
def four : Expr := .trans (.trans (.trans (.trans (.var "x"))))
def mixed : Expr := .add (.trans (.var "x")) (.trans (.lit B))

def ex1aAnswer : Expr := .var "x"

theorem ex1a : opt four = ex1aAnswer := by rfl

theorem ex1b : Steps four (.var "x") :=
  .step (.pair _) (.step (.pair _) (.refl _))

theorem ex1c : NoPair mixed :=
  ⟨⟨True.intro, True.intro⟩, True.intro, True.intro⟩

theorem ex1d : opt mixed = mixed := by rfl
```

## C03-CONTEXT · 문맥으로 읽기
%%%
tag := "sol-C03-CONTEXT"
%%%

$`T(⟨B⟩+T(T(x)))`의 구멍은 덧셈의 오른쪽 안이고, 그 위에 $`T`가 한 겹 있다. $`C=T(⟨B⟩+□)`, $`d=x`다. 유도 항은 `.inT (.inR _ (.pair _))`이다. 문맥을 바깥에서 안으로 읽은 순서(전치, 덧셈의 오른쪽, 구멍)와 규칙을 안에서 바깥으로 쌓은 순서가 거울이다.

위치는 셋이다. 왼쪽의 쌍은 $`C=□+T(T(T(x)))`, $`d=y`다. 오른쪽 세 겹에서 뿌리의 쌍은 $`C=T(T(y))+□`, $`d=T(x)`이고, 한 겹 안쪽의 쌍은 $`C=T(T(y))+T(□)`, $`d=x`다. 뒤의 둘은 한 걸음 뒤에 같은 식 $`T(T(y))+T(x)`를 내고, 왼쪽 쌍은 다른 식 $`y+T(T(T(x)))`를 낸다. 한 걸음 뒤의 식은 모두 2가지다. 위치는 3곳이지만 결과는 2가지라는 점이 §3.2의 ‘유도’와 ‘결과’의 구별이다.

$`T(x)+T(y)`에서 첫 `cases h`는 왼쪽 변의 뿌리가 덧셈이어서 `pair`를 배제하고 `inL`·`inR`만 남긴다. 둘째 `cases`에서는 $`T(x)`나 $`T(y)`의 자식이 변수여서 `pair`가 배제되고, 남은 `inT`가 요구하는 $`x⟶v`는 잎에서 성립하지 않는다(`leaf_stuck`).

```lean -keep
def nested : Expr := .trans (.add (.lit B) (.trans (.trans (.var "x"))))

def ctxN : Ctx := .trans (.addR (.lit B) .hole)
def dN : Expr := .var "x"

theorem ex2a : nested = plug ctxN (.trans (.trans dN)) ∧
    Expr.trans (.add (.lit B) (.var "x")) = plug ctxN dN := ⟨rfl, rfl⟩

theorem ex2a_rewrites : Rewrites nested (.trans (.add (.lit B) (.var "x"))) :=
  .inT (.inR _ (.pair _))

def pairs3 : Expr :=
  .add (.trans (.trans (.var "y"))) (.trans (.trans (.trans (.var "x"))))

def ctxL : Ctx := .addL .hole (.trans (.trans (.trans (.var "x"))))
def dL : Expr := .var "y"

def ctxR : Ctx := .addR (.trans (.trans (.var "y"))) .hole
def dR : Expr := .trans (.var "x")

def ctxI : Ctx := .addR (.trans (.trans (.var "y"))) (.trans .hole)
def dI : Expr := .var "x"

theorem ex2b : pairs3 = plug ctxL (.trans (.trans dL)) ∧
    pairs3 = plug ctxR (.trans (.trans dR)) ∧
    pairs3 = plug ctxI (.trans (.trans dI)) := ⟨rfl, rfl, rfl⟩

theorem ex2b_same : plug ctxR dR = plug ctxI dI := rfl

theorem ex2b_differ : plug ctxL dL ≠ plug ctxR dR := by
  intro h
  cases h

theorem ex2c (v : Expr) :
    ¬ Rewrites (.add (.trans (.var "x")) (.trans (.var "y"))) v := by
  intro h
  cases h with
  | inL _ h' =>
    cases h' with
    | inT h'' => exact leaf_stuck _ _ h''
  | inR _ h' =>
    cases h' with
    | inT h'' => exact leaf_stuck _ _ h''
```

## C03-PROBE · 결함을 드러내는 입력
%%%
tag := "sol-C03-PROBE"
%%%

$`y=B`이면 원래 식은 $`A+B`(행 $`[[−1,0,1],[2,3,4]]`), `dupLeft`의 결과는 $`A+A`(행 $`[[−4,−2,0],[2,4,6]]`)다. 둘 다 2×3으로 성공하고 원소만 다르다.

$`y=D`이면 $`x`와 $`y`는 모두 성공해 $`A`(2×3)와 $`D`(3×1)를 낸다. 원래 식의 오류는 두 값을 받은 부모 덧셈의 모양 검사에서 나와 $`\mathrm{mismatch}(2×3,\,3×1)`이다. `dupLeft`는 부모의 오른쪽 자리에 $`x`를 넣어 $`A+A`를 만들므로 이 검사가 통과한다. 결함이 가린 것은 ‘오른쪽 식의 오류’가 아니라 두 피연산자의 모양 불일치다.

```lean -keep
def dupLeft : Expr → Expr
  | .add l _ => .add l l
  | e => e

def probeAdd : Expr := .add (.var "x") (.var "y")

def trial (y : Matrix) : Observation × Observation :=
  (observe (inputs A y) probeAdd, observe (inputs A y) (dupLeft probeAdd))

def valuesDiffer : Observation × Observation → Bool
  | (.ok (a, es), .ok (b, fs)) => a == b && es != fs
  | _ => false

def errorDisappears : Observation × Observation → Bool
  | (.error _, .ok _) => true
  | _ => false

def sameShapeY : Matrix := B

theorem ex3a : valuesDiffer (trial sameShapeY) = true := by decide

def badShapeY : Matrix := D

theorem ex3b : errorDisappears (trial badShapeY) = true := by decide
```

## C03-SYMMETRY · 대칭과 비대칭
%%%
tag := "sol-C03-SYMMETRY"
%%%

대칭행렬 $`[[0,1],[1,2]]`에서는 $`\mathrm{badDrop}(x)`와 $`T(x)`가 같다. 비대칭 $`[[0,1],[2,3]]`에서는 $`T(x)=[[0,2],[1,3]]`이어서 원소가 갈라진다. 모양 2×2만 비교하면 이 결함은 들키지 않는다.

`xs`가 $`B`(2×3), `ys`가 $`D`(3×1)이면 $`T(x)+T(y)`는 $`\mathrm{mismatch}(3×2,\,1×3)`, $`T(x+y)`는 $`\mathrm{mismatch}(2×3,\,3×1)`이다. 두 식은 피연산자의 좌우 순서를 유지한 채 각 모양의 행과 열만 서로 바뀐다. 두 입력이 모두 정사각형이면 $`(r,r)`과 $`(s,s)`는 행과 열을 바꿔도 같아서 두 식이 같은 오류를 낸다. 예컨대 2×2와 3×3에서는 둘 다 $`\mathrm{mismatch}(2×2,\,3×3)`이다.

```lean -keep
def blindM : Matrix := ⟨2, 2, fun i j => Int.ofNat (i.val + j.val)⟩
def sharpM : Matrix := ⟨2, 2, fun i j => Int.ofNat (2 * i.val + j.val)⟩

theorem ex4a_blind :
    observe (inputs blindM blindM) (badDrop (.var "x")) =
      observe (inputs blindM blindM) (.trans (.var "x")) := by decide

theorem ex4a_sharp :
    observe (inputs sharpM sharpM) (badDrop (.var "x")) ≠
      observe (inputs sharpM sharpM) (.trans (.var "x")) := by decide

def xs : Matrix := B
def ys : Matrix := D

theorem ex4b :
    observe (inputs xs ys) distLeft ≠ observe (inputs xs ys) distRight := by decide
```

## C03-LITERAL · 리터럴 접기
%%%
tag := "sol-C03-LITERAL"
%%%

`walk_equiv`는 가정 `∀ c, f c ≈ T(c)`만 요구한다. $`\mathrm{cancelPair}`에서 `foldLiteral`로 바뀌면 자식이 전치인 경우와 나머지 경우의 증명은 그대로이고, 자식이 리터럴인 경우만 새 의무가 된다. $`T(⟨m⟩)`의 결과는 $`\mathrm{ok}(τ(m))`이고 $`⟨τ(m)⟩`의 결과도 같으므로 `rfl`이다. 새 규칙 `lit`의 건전성도 같은 한 줄이다. `walk_equiv`의 귀납 자체는 다시 하지 않는다. `foldedB`는 $`⟨τ(B)⟩`이고, $`τ(B)`는 모든 원소가 1인 3×2 행렬이다.

```lean -keep
inductive Rewrites₂ : Expr → Expr → Prop where
  | pair (d : Expr) : Rewrites₂ (.trans (.trans d)) d
  | lit (m : Matrix) : Rewrites₂ (.trans (.lit m)) (.lit (transpose m))
  | inT {u v : Expr} : Rewrites₂ u v → Rewrites₂ (.trans u) (.trans v)
  | inL {u v : Expr} (r : Expr) : Rewrites₂ u v → Rewrites₂ (.add u r) (.add v r)
  | inR (l : Expr) {u v : Expr} : Rewrites₂ u v → Rewrites₂ (.add l u) (.add l v)

theorem Rewrites₂.sound {u v : Expr} (h : Rewrites₂ u v) : u ≈ v := by
  induction h with
  | pair d => exact trans_trans d
  | lit m => intro ρ; rfl
  | inT _ ih => exact congr_trans ih
  | inL r _ ih => exact congr_addL r ih
  | inR l _ ih => exact congr_addR l ih

def foldLiteral : Expr → Expr
  | .lit m => .lit (transpose m)
  | .trans d => d
  | c => .trans c

theorem foldLiteral_equiv (c : Expr) : foldLiteral c ≈ .trans c := by
  cases c with
  | lit m => intro ρ; rfl
  | trans d => exact equiv_symm (trans_trans d)
  | var x => exact equiv_refl _
  | add l r => exact equiv_refl _

theorem foldLiteral_walk (e : Expr) : walk foldLiteral e ≈ e :=
  walk_equiv foldLiteral foldLiteral_equiv e

def foldedB : Expr := .lit (transpose B)

theorem foldedB_spec : walk foldLiteral (.trans (.lit B)) = foldedB := rfl
```

## C03-IDEMPOTENT · 고정점과 멱등성
%%%
tag := "sol-C03-IDEMPOTENT"
%%%

`NoPair`인 식에서는 $`\mathrm{cancelPair}`가 전치를 되붙이기만 한다. 전치 가지는 자식이 전치가 아님(`h.1`)을 보여 $`T`를 그대로 두고, 덧셈 가지는 두 귀납가정을 쓴다. 그러므로 $`\mathrm{opt}(e)`는 정리 3.8로 `NoPair`이고, $`\mathrm{opt}`를 한 번 더 적용해도 변하지 않는다.

```lean -keep
theorem opt_fixed (e : Expr) (h : NoPair e) : opt e = e := by
  induction e with
  | lit m => rfl
  | var x => rfl
  | add l r ihL ihR =>
    simp only [opt, walk] at *
    rw [ihL h.1, ihR h.2]
  | trans c ih =>
    simp only [opt, walk] at *
    rw [ih h.2]
    cases c with
    | trans d => exact h.1.elim
    | lit m => rfl
    | var x => rfl
    | add l r => rfl

theorem opt_idem (e : Expr) : opt (opt e) = opt e := opt_fixed (opt e) (opt_normal e)
```

## C03-REACH · `opt e`는 규칙으로 도달
%%%
tag := "sol-C03-REACH"
%%%

$`\mathrm{opt}(c)`가 $`T(d)`이면 $`T(\mathrm{opt}(c))=T(T(d))`에서 규칙 하나(`pair`)로 $`d`가 된다. $`\mathrm{cancelPair}(\mathrm{opt}(c))=d`이므로 맞다. 그 밖의 경우 $`\mathrm{cancelPair}`는 $`T`를 되붙이므로 걸음이 0번이다. 덧셈은 왼쪽과 오른쪽을 차례로 고친다.

```lean -keep
theorem steps_append {u v w : Expr} (h₁ : Steps u v) (h₂ : Steps v w) : Steps u w := by
  induction h₁ with
  | refl _ => exact h₂
  | step r _ ih => exact .step r (ih h₂)

theorem steps_congrT {u v : Expr} (h : Steps u v) : Steps (.trans u) (.trans v) := by
  induction h with
  | refl _ => exact .refl _
  | step r _ ih => exact .step (.inT r) ih

theorem steps_congrAdd {l l' r r' : Expr} (hl : Steps l l') (hr : Steps r r') :
    Steps (.add l r) (.add l' r') := by
  have left : ∀ {a b : Expr}, Steps a b → Steps (.add a r) (.add b r) := by
    intro a b h
    induction h with
    | refl _ => exact .refl _
    | step s _ ih => exact .step (.inL r s) ih
  have right : ∀ {a b : Expr}, Steps a b → Steps (.add l' a) (.add l' b) := by
    intro a b h
    induction h with
    | refl _ => exact .refl _
    | step s _ ih => exact .step (.inR l' s) ih
  exact steps_append (left hl) (right hr)

theorem opt_steps (e : Expr) : Steps e (opt e) := by
  induction e with
  | lit m => exact .refl _
  | var x => exact .refl _
  | trans c ih =>
    have h₁ : Steps (.trans c) (.trans (opt c)) := steps_congrT ih
    have h₂ : Steps (.trans (opt c)) (cancelPair (opt c)) := by
      cases hc : opt c with
      | trans d => exact .step (.pair d) (.refl _)
      | lit m => exact .refl _
      | var x => exact .refl _
      | add l r => exact .refl _
    exact steps_append h₁ h₂
  | add l r ihL ihR => exact steps_congrAdd ihL ihR
```

## C03-WRAP · 변수마다 전치 두 개
%%%
tag := "sol-C03-WRAP"
%%%

변수마다 $`T(T(x))`를 넣은 식에서 각 변수 자리에 문맥 $`C`와 $`d=x`로 `pair`를 한 번씩 쓰면 원래 식이다. 같은 사실을 의미로만 보면 `trans_trans`가 각 변수에서 쓰이는 것이고, 규칙의 말로는 Pair가 변수 개수만큼 쓰인다.

```lean -keep
def wrapVars : Expr → Expr
  | .lit m => .lit m
  | .var x => .trans (.trans (.var x))
  | .trans e => .trans (wrapVars e)
  | .add l r => .add (wrapVars l) (wrapVars r)

theorem steps_trans_congr {u v : Expr} (h : Steps u v) :
    Steps (.trans u) (.trans v) := by
  induction h with
  | refl _ => exact .refl _
  | step r _ ih => exact .step (.inT r) ih

theorem steps_add_congr {l l' r r' : Expr} (hl : Steps l l') (hr : Steps r r') :
    Steps (.add l r) (.add l' r') := by
  induction hl with
  | refl l =>
    induction hr with
    | refl _ => exact .refl _
    | step s _ ih => exact .step (.inR l s) ih
  | step s _ ih => exact .step (.inL r s) ih

theorem wrap_steps (e : Expr) : Steps (wrapVars e) e := by
  induction e with
  | lit m => exact .refl _
  | var x => exact .step (.pair _) (.refl _)
  | trans c ih => exact steps_trans_congr ih
  | add l r ihL ihR => exact steps_add_congr ihL ihR

theorem wrap_equiv (e : Expr) : wrapVars e ≈ e := (wrap_steps e).sound
```

## C03-SCALE · 스칼라곱
%%%
tag := "sol-C03-SCALE"
%%%

$`T`와 그 아래 식 사이에 `scale`이 있으면 $`T(a·T(e))`의 두 $`T`는 이웃이 아니므로 Pair가 적용되지 않는다. 그러므로 `SNoPair (a·e)`는 `SNoPair e`이고 $`a·T(T(x))`는 `SNoPair`가 아니다. $`T(a·T(x))`는 의미상 $`a·x`와 같지만 이 장의 규칙은 지우지 못한다.

$`x=D`이면 $`x+⟨B⟩`가 $`\mathrm{mismatch}(3×1,\,2×3)`으로 실패하고 $`0·e`도 같은 오류를 보고한다. 상수 `⟨Z23⟩`은 성공하므로 $`0·e`를 상수로 바꾸는 최적화는 오류를 지운다. $`x`의 모양이 2×3인 모든 환경($`A`, $`B` 포함)에서는 $`x+⟨B⟩`가 성공하고 $`0·(x+⟨B⟩)`가 2×3 영행렬 `Z23`을 내어 값이 같다. 그러므로 이 후보는 성공하는 입력에서는 옳고 실패하는 입력에서만 어긋난다. 어긋남은 한 환경 $`ρ_D`로 충분하다.

```lean -keep
def SEquiv (u v : SExpr) : Prop := ∀ ρ, seval ρ u = seval ρ v

theorem swalk_value {ρ : Env} (f : SExpr → SExpr)
    (law : ∀ c, seval ρ (f c) = (seval ρ c).map transpose) (e : SExpr) :
    seval ρ (swalk f e) = seval ρ e := by
  induction e with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    change seval ρ (f (swalk f c)) = (seval ρ c).map transpose
    rw [law, ih]
  | add l r ihL ihR =>
    simp only [swalk, seval]
    rw [ihL, ihR]
  | scale a c ih => simp only [swalk, seval]; rw [ih]

def SNoPair : SExpr → Prop
  | .lit _ | .var _ => True
  | .add l r => SNoPair l ∧ SNoPair r
  | .trans (.trans _) => False
  | .trans e => SNoPair e
  | .scale _ e => SNoPair e

theorem scancel_normal (c : SExpr) (h : SNoPair c) : SNoPair (scancel c) := by
  cases c with
  | trans d =>
    cases d with
    | trans d' => exact h.elim
    | lit m => exact h
    | var x => exact h
    | add l r => exact h
    | scale a e => exact h
  | lit m => exact h
  | var x => exact h
  | add l r => exact h
  | scale a e => exact h

theorem sopt_normal (e : SExpr) : SNoPair (swalk scancel e) := by
  induction e with
  | lit m => trivial
  | var x => trivial
  | trans c ih => exact scancel_normal _ ih
  | add l r ihL ihR => exact ⟨ihL, ihR⟩
  | scale a c ih => exact ih

theorem scale_not_normal : ¬ SNoPair (.scale 2 (.trans (.trans (.var "x")))) :=
  fun h => h

def Z23 : Matrix := ⟨2, 3, fun _ _ => 0⟩

theorem zero_const_not_equiv :
    ¬ SEquiv (.scale 0 (.add (.var "x") (.lit B))) (.lit Z23) := by
  intro h
  have e1 : seval ρD (.scale 0 (.add (.var "x") (.lit B))) =
      .error (.shapeMismatch (3, 1) (2, 3)) := rfl
  have h2 := h ρD
  rw [e1] at h2
  cases h2
```

```lean -show
end Chapter03
```
