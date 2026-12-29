-- English SHA-256: 84dda51288b2161043bbd9df66abd1c12dcaad52e9c0429cfec972178ed56469
-- Terminology SHA-256: b9537985aa25963c3d467b4c45be931487875bba8dfa4694cda39a406115e6ac
import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Translations.Ch03

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "의미 동치와 재작성 규칙" =>
%%%
tag := "ch04"
file := "chapter-04"
%%%

:::chapterGuide
*이 장에서.* 두 식이 모든 입력에서 같은 결과를 낸다는 말을 정하고, 이웃한 두 전치를 지우는 일을 규칙으로 적고, 고쳐 쓴 자리가 더 큰 식 안에 있어도 값과 첫 오류가 그대로임을 증명한다.

*선수 지식.* 2장과 3장.

*이어지는 내용.* 5장은 이런 쌍을 한 번의 순회로 모두 지우는 최적화기를 만들고, 그것이 결과를 지킴을 증명한다.
:::

*Lean 4* · [이 장의 Lean 파일](lean/Ch04.html) · [전체 Lean 소스](lean/index.html) · 모듈 `Chapter04` · 실습·과제 3문항 (`C04-CONTEXT`–`C04-WRAP`)

:::keyTerms
용어 :: 기호 / Lean :: 뜻 :: 첫 등장
의미 동치 :: $`u ≈ v`, `Equiv` :: `∀ ρ, eval ρ u = eval ρ v`: 모든 환경에서 같은 행렬 또는 같은 첫 오류를 내는 관계 :: §4.1
재작성 :: $`u ⟶ v`, `Rewrites` :: 식 안의 한 자리에서 인접한 전치 쌍 $`T(T(d))`를 지우는 한 걸음 :: §4.2, §4.4
문맥 :: $`C`, `Ctx`, `plug` :: 부분식이 들어갈 구멍 $`□` 하나를 품은 바깥 식 틀 :: §4.5
합동 :: `congr_trans`, `congr_addL`, `congr_addR` :: 부분식을 의미 동치인 식으로 갈아끼워도 전체 식의 의미 동치가 유지되는 성질 :: §4.3–4.4
:::

최적화 컴파일러는 입력을 보기 전에 프로그램을 고쳐 쓴다. 고쳐 쓰기는 프로그램을 실행하는 쪽이 알아챌 수 없을 때만 허용된다. 값이 그대로여야 하고, 프로그램이 실패할 때는 오류도 그대로여야 한다.

*어떤 재작성이 값과 첫 오류를 모두 지키는가?*

2·3장의 평가기가 이상화된 인터프리터라면 이 장의 규칙은 이상화된 최적화기다. 두 식이 동치라는 말을 정의하고, 아무 자리에서나 쌍 $`T(T(d))` 하나를 지우는 일을 규칙 네 개로 적고, 이 규칙으로 고쳐 쓴 모든 걸음이 건전함을 증명한다.

:::figureDiagram "ch04-context-congruence"
문맥 `C = ⟨B⟩ + □`에 `T(T(x))`와 `x`를 채워 넣었을 때 `ρ_A`의 성공 합과 `ρ_D`의 왼쪽 우선 모양 불일치 첫 오류가 모두 보존되는 구조.
:::

:::table +header
*
  * 비교 기준
  * 구문 상등 (`u = v`)
  * 의미 동치 (`u ≈ v`)
*
  * 정의
  * `Expr` 생성자 식 나무가 마디마다 완전히 같음
  * 모든 환경 `ρ`에서 `∀ ρ, eval ρ u = eval ρ v`가 성립
*
  * 이중 전치
  * `Expr.trans (.trans d) ≠ d` (마디 수가 `2`만큼 다름)
  * `Expr.trans (.trans d) ≈ d` (`trans_trans`, 보조정리 4.3)
*
  * 오류 민감성
  * 같은 식 나무이므로 자명하게 같은 결과를 냄
  * 실패할 때도 모양 쌍 `(p, q)`의 순서까지 똑같은 `EvalError` 오류를 요구
*
  * 문맥 `C` 안의 합동
  * Lean의 `=`에 기본 내장 (`rw`로 어느 자리든 치환)
  * 생성자별로 합동 보조정리(`congr_trans`, `congr_addL`, `congr_addR`)를 증명해야 함
:::

이 장이 쓰는 앞 장의 결과는 다음과 같다.

:::table +header
*
  * 번호
  * 진술
  * Lean 이름
*
  * 정리 1.5
  * 행렬을 두 번 전치하면 제자리다: $`τ(τ(m))=m`.
  * `transpose_twice`
*
  * 정의 2.4
  * 덧셈은 왼쪽 피연산자부터 평가하고 첫 오류에서 멈춘다. 전치는 오류를 그대로 전달한다.
  * `eval`
*
  * 정의 3.1, 정리 3.2
  * 정의 3.1은 규칙을 귀납 술어로 적는다. 정리 3.2는 $`ρ⊢e⇓R`이면 $`\mathrm{eval}\ ρ\ e=R`이라고 말하며, 유도에 대한 규칙 귀납으로 증명한다.
  * `Evaluates`, `Evaluates.toEval`
:::

```lean -show
namespace Chapter04

open Chapter01 (Matrix shape transpose transpose_twice sample column view toRows)
open Chapter01 (scaleMatrix)
open Chapter02 (Expr Env eval inputs observe Observation EvalError SExpr seval)
```

예는 앞 장들의 것을 그대로 쓴다. $`A=[[−2,−1,0],[1,2,3]]`와 $`B`는 2×3이고 $`B`의 원소는 모두 1이며, $`D=[[2],[1],[0]]`는 3×1이다. 환경 $`ρ_A`는 $`x`에 $`A`를, $`ρ_D`는 $`x`에 $`D`를 주고, 두 환경 모두 다른 이름에는 $`D`를 준다. 관통 예 $`E=T(T(x+⟨B⟩))`는 $`ρ_A`에서 $`\mathrm{ok}(S)`를 낸다. 여기서 $`S=A+B=[[−1,0,1],[2,3,4]]`다. $`ρ_D`에서는 $`\mathrm{error}(\mathrm{mismatch}(3×1,\,2×3))`을 낸다.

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
example : Chapter04.A = Chapter02.A := rfl
example : Chapter04.B = Chapter02.B := rfl
example : Chapter04.D = Chapter02.D := rfl
example : Chapter04.ρA = Chapter02.ρA := rfl
example : Chapter04.ρD = Chapter02.ρD := rfl
example : Chapter04.sumExpr = Chapter02.sumExpr := rfl
example : Chapter04.bigE = Chapter02.bigE := rfl

#guard view A == ((2, 3), [[-2, -1, 0], [1, 2, 3]])
#guard view D == ((3, 1), [[2], [1], [0]])
#guard view B == ((2, 3), [[1, 1, 1], [1, 1, 1]])
#guard observe ρA sumExpr == .ok ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard observe ρA (.trans sumExpr) == .ok ((3, 2), [[-1, 2], [0, 3], [1, 4]])
#guard observe ρA bigE == .ok ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard observe ρD sumExpr == .error (.shapeMismatch (3, 1) (2, 3))
#guard observe ρD bigE == .error (.shapeMismatch (3, 1) (2, 3))
```

증명은 식의 종류마다 하나씩 있는 `eval`의 등식 네 개로 고쳐 쓴다. 정의를 펼치면 양변이 같은 항이 되므로 증명은 모두 `rfl`이다.

```lean (name := eval_eqs)
theorem eval_lit (ρ : Env) (m : Matrix) : eval ρ (.lit m) = .ok m := rfl

theorem eval_var (ρ : Env) (x : String) : eval ρ (.var x) = .ok (ρ x) := rfl

theorem eval_trans (ρ : Env) (e : Expr) :
    eval ρ (.trans e) = (eval ρ e).map transpose := rfl

theorem eval_add (ρ : Env) (l r : Expr) :
    eval ρ (.add l r) =
      (eval ρ l).bind fun a => (eval ρ r).bind fun b => Chapter02.addMatrices a b := rfl
```

`eval_trans`의 `.map transpose`는 성공값에만 `transpose`를 적용하고 오류는 그대로 넘긴다.

# 같은 결과라는 말
%%%
tag := "same-result"
%%%

$`E`의 바깥 전치 두 개를 지워 보자. $`ρ_A`에서 $`x+⟨B⟩`는 $`E`처럼 $`S`를 낸다. $`ρ_D`에서는 그 덧셈이 $`\mathrm{mismatch}(3×1,\,2×3)`으로 실패하고, $`E`는 같은 오류를 두 전치 너머로 전달한다. 환경 두 개는 모든 환경에 대한 증명이 아니다. 그리고 둘째 환경은 ‘같다’가 무엇을 포함해야 하는지 보여 준다. 오류도 같아야 한다.

*정의 4.1 (의미 동치).* 두 식 $`u`와 $`v`가 모든 환경 $`ρ`에서 $`\mathrm{eval}\ ρ\ u=\mathrm{eval}\ ρ\ v`이면 둘은 *의미 동치*이고, $`u≈v`로 쓴다. 결과가 행렬이면 두 축과 모든 원소가 같고, 오류이면 원인과 두 모양의 순서까지 같다.

모양의 순서는 곧바로 차이를 만든다. $`x+⟨B⟩`와 $`⟨B⟩+x`는 정수 덧셈의 교환법칙 덕분에 $`ρ_A`에서 둘 다 $`S`를 낸다. $`ρ_D`에서는 앞의 식이 $`\mathrm{mismatch}(3×1,\,2×3)`으로, 뒤의 식이 $`\mathrm{mismatch}(2×3,\,3×1)`로 실패한다. 그러므로 $`x+⟨B⟩≈⟨B⟩+x`는 거짓이고, 환경 $`ρ_D` 하나가 이를 반박한다.

두 식이 모두 성공하는 곳에서만 값을 비교하는 약한 관계라면 이 두 식은 같아진다. 그러나 그 관계에서는 모든 환경에서 실패하는 식, 예컨대 $`⟨B⟩+⟨D⟩`가 어떤 식과도 같아지고, 최적화기가 실패하는 프로그램을 값을 내는 프로그램으로 바꿀 수 있다. 정의 4.1은 질문이 요구하는 만큼만 요구한다. 성공하면 같은 값, 실패하면 같은 첫 오류다.

Lean에서 정의는 한 줄이다. `≈`는 이미 코어 클래스 `HasEquiv`의 표기이므로, 코어 표기와 충돌할 새 중위 연산자 대신 `instance`를 준다. 등식의 양변은 `Except EvalError Matrix` 타입이다.

```lean (name := Equiv)
def Equiv (u v : Expr) : Prop := ∀ ρ, eval ρ u = eval ρ v

instance : HasEquiv Expr := ⟨Equiv⟩
```

동치를 반박하는 데는 환경 하나면 된다. 아래 보조정리는 어떤 $`ρ`에서 관찰 `observe ρ u`와 `observe ρ v`(모양과 행, 또는 오류)가 다르면 $`u≈v`가 거짓이라고 말한다. 증명은 동치 `heq`를 받아 `heq ρ`를 같은 관찰로 바꾸는 함수이고, 이것이 `h`와 모순된다. 이어서 `decide`가 $`ρ_D`에서 $`x+⟨B⟩`와 $`⟨B⟩+x`가 다름을 계산으로 확인한다.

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

등호가 반사·대칭·추이 관계이므로, $`ρ`마다 한 번씩 쓰면 $`≈`도 그렇다. $`u≈v`의 증명은 환경을 받아 등식을 내는 함수이므로, 세 성질 모두 $`ρ`에 대한 `fun`이다.

```lean
theorem equiv_refl (e : Expr) : e ≈ e := fun _ => rfl

theorem equiv_symm {u v : Expr} (h : u ≈ v) : v ≈ u := fun ρ => (h ρ).symm

theorem equiv_trans {u v w : Expr} (h₁ : u ≈ v) (h₂ : v ≈ w) : u ≈ w :=
  fun ρ => (h₁ ρ).trans (h₂ ρ)
```

# 전치 한 쌍을 지우는 규칙
%%%
tag := "pair-rule"
%%%

이제 ‘전치 두 개를 지운다’를 규칙으로 적는다. 판단 $`u⟶v`는 “$`u`의 한 자리에서 쌍 $`T(T(\cdot))` 하나를 지우면 $`v`가 된다”로 읽는다. 지우는 일은 공리 하나가 맡고, 규칙 세 개가 그 공리를 식 안으로 옮긴다.

*정의 4.2 (쌍 제거 규칙).* 판단 $`u⟶v`는 다음 네 규칙으로 정의한다.

$$`\dfrac{}{\text{T(T(d)) ⟶ d}}\;\textsf{Pair}\qquad \dfrac{\text{u ⟶ v}}{\text{T(u) ⟶ T(v)}}\;\textsf{InT}\qquad \dfrac{\text{u ⟶ v}}{\text{u + r ⟶ v + r}}\;\textsf{InL}\qquad \dfrac{\text{u ⟶ v}}{\text{l + u ⟶ l + v}}\;\textsf{InR}`

Pair에는 전제가 없다. 어떤 식 $`d`에 대해서도 $`T(T(d))`가 $`d`가 될 수 있다. InT는 “$`u`가 한 걸음에 $`v`로 고쳐지면 $`T(u)`는 $`T(v)`로 고쳐진다”로 읽는다. InL은 덧셈의 왼쪽 피연산자를 고치고 오른쪽 $`r`은 그대로 둔다. InR은 오른쪽을 고치고 왼쪽 $`l`은 그대로 둔다. 리터럴과 변수에는 어느 규칙도 적용되지 않고, 한 번 쓸 때마다 쌍 하나를 지운다.

네 식의 유도를 보자. 첫째는 뿌리에서 $`d=x+⟨B⟩`로 Pair를 쓴다. 둘째는 $`d=x`인 Pair를 InR 위에 놓는다.

$$`\dfrac{}{\text{T(T(x+⟨B⟩)) ⟶ x+⟨B⟩}}\;\textsf{Pair}\qquad \dfrac{\dfrac{}{\text{T(T(x)) ⟶ x}}\;\textsf{Pair}}{\text{⟨B⟩+T(T(x)) ⟶ ⟨B⟩+x}}\;\textsf{InR}`

식 $`T(T(T(x)))`에는 같은 판단의 유도가 둘 있다. 뿌리에서 $`d=T(x)`로 Pair를 쓰거나, InT 아래에서 $`d=x`로 Pair를 쓴다. 규칙은 어느 쌍을 지울지 정하지 않으므로 두 유도는 두 _위치_다. 여기서는 둘 다 $`T(x)`를 낸다.

$$`\dfrac{}{\text{T(T(T(x))) ⟶ T(x)}}\;\textsf{Pair}\qquad \dfrac{\dfrac{}{\text{T(T(x)) ⟶ x}}\;\textsf{Pair}}{\text{T(T(T(x))) ⟶ T(x)}}\;\textsf{InT}`

$`T(T(x))+T(T(y))`에서는 두 위치가 다른 식을 낸다. 왼쪽을 지우면 $`x+T(T(y))`, 오른쪽을 지우면 $`T(T(x))+y`다. 유도의 수는 위치를 세고, 결과의 수는 그 위치들이 낳는 서로 다른 식을 센다.

$$`\dfrac{\dfrac{}{\text{T(T(x)) ⟶ x}}\;\textsf{Pair}}{\text{T(T(x))+T(T(y)) ⟶ x+T(T(y))}}\;\textsf{InL}\qquad \dfrac{\dfrac{}{\text{T(T(y)) ⟶ y}}\;\textsf{Pair}}{\text{T(T(x))+T(T(y)) ⟶ T(T(x))+y}}\;\textsf{InR}`

# 규칙이 결과를 바꾸지 않는 이유
%%%
tag := "rule-soundness"
%%%

한 걸음의 유도는 Pair에서 시작한다. Pair는 쌍을 지우는 자리의 판단을 주고, InT, InL, InR은 그 판단을 바깥 식에 적용한다. 그래서 증명에는 두 사실이 필요하다. 지운 자리의 결과가 그대로라는 사실(보조정리 4.3), 그리고 부분식을 동치인 식으로 바꿔도 전체 결과가 그대로라는 사실(보조정리 4.4)이다.

*보조정리 4.3 (전치 한 쌍).* 모든 식 $`d`에 대해 $`T(T(d))≈d`이다.

_증명._ $`ρ`를 고정한다. 전치 등식을 두 번 쓰면 $`\mathrm{eval}\ ρ\ (T(T(d)))`는 $`\mathrm{eval}\ ρ\ d`의 성공값에 $`τ`를 두 번 적용한 것이다. 증명은 $`d`의 모양이 아니라 결과만 보므로 경우는 둘이다.

_경우 $`\mathrm{error}(δ)`._ 전치는 오류를 그대로 전달하므로 양변이 모두 $`\mathrm{error}(δ)`다.

_경우 $`\mathrm{ok}(m)`._ 왼쪽은 $`\mathrm{ok}(τ(τ(m)))`이고, 정리 1.5에 따라 $`\mathrm{ok}(m)`이다. □

$`d=x+⟨B⟩`에서 두 경우는 도입의 두 환경이다. $`ρ_A`에서는 $`\mathrm{ok}(S)`, $`ρ_D`에서는 오류 $`\mathrm{mismatch}(3×1,\,2×3)`이다.

*보조정리 4.4 (합동).* $`u≈v`이면 (ⓐ) $`T(u)≈T(v)`, (ⓑ) 모든 $`r`에 대해 $`u+r≈v+r`, (ⓒ) 모든 $`l`에 대해 $`l+u≈l+v`이다.

_증명._ $`ρ`를 고정한다. 가정에서 $`\mathrm{eval}\ ρ\ u=\mathrm{eval}\ ρ\ v`를 얻는다.

(ⓐ) $`T(u)`의 결과는 $`u`의 결과에만 달려 있고, 두 결과는 같다.

(ⓑ) $`u+r`의 결과는 $`u`의 결과, $`r`의 결과, 모양 검사에 이 순서로만 달려 있다. 첫째를 같은 $`v`의 결과로 바꿔도 달라지는 것이 없다.

(ⓒ) _$`l`이 $`δ`로 실패하면_ $`l+u`와 $`l+v`는 모두 오른쪽을 평가하지 않고 $`\mathrm{error}(δ)`로 끝난다. _$`l`이 행렬 $`a`를 내면_ 계산은 같은 두 결과, 곧 $`u`와 $`v`의 결과로 이어진다. □

(ⓒ)의 두 경우는 오른쪽 피연산자를 고칠 때 의미가 있다. $`(⟨B⟩+⟨D⟩)+T(T(x))`에서는 왼쪽이 모든 환경에서 $`\mathrm{mismatch}(2×3,\,3×1)`로 실패한다. 오른쪽은 평가되지 않으므로 오른쪽을 고친 흔적이 드러날 수 없다. $`⟨B⟩+T(T(x))`에서는 왼쪽이 성공하고, 오른쪽은 고치기 전과 후에 같은 행렬로 모양 검사에 이른다.

:::table +header
*
  * 식
  * $`ρ_A`에서의 결과
  * $`ρ_D`에서의 결과
*
  * $`⟨B⟩+T(T(x))`
  * 오른쪽 $`τ(τ(A))=A`, 합 $`B+A=S`
  * 오른쪽 $`τ(τ(D))=D`, $`\mathrm{mismatch}(2×3,\,3×1)`
*
  * $`⟨B⟩+x`
  * 오른쪽 $`A`, 합 $`B+A=S`
  * 오른쪽 $`D`, $`\mathrm{mismatch}(2×3,\,3×1)`
:::

:::annotatedFormula
$`u = \mathrm{plug}\ C\ (T(T(d))),\quad v = \mathrm{plug}\ C\ d \;\Longrightarrow\; (u \longrightarrow v) \;\Longrightarrow\; (u \approx v)`

*국소 재작성 (`Pair`)*: 구멍 자리에서 $`T(T(d)) \longrightarrow d`를 지우며, `eval ρ d`가 `.ok m`일 때는 `transpose_twice`로, `.error δ`일 때는 오류 전달 불변성으로 `trans_trans`가 정당화한다.

*문맥 합동 끌어올림 (`InT`, `InL`, `InR`)*: 바깥을 감싼 `.trans`와 `.add` 생성자를 따라 어느 피연산자가 먼저 실패하는지 바꾸지 않고 `u ≈ v`를 전체 식까지 끌어올린다.
:::

*증명 전략.* 재작성 유도 `h : Rewrites u v`에 대한 *규칙 귀납*(`induction h with`)으로 `Rewrites.sound`를 증명한다. 증명을 국소 동치 보조정리 하나(`trans_trans : T(T(d)) ≈ d`)와 한 겹 합동 보조정리 셋(`congr_trans`, `congr_addL`, `congr_addR`)으로 미리 분리해 두면 귀납의 네 갈래가 모두 `exact` 한 줄로 끝난다. 바닥 규칙 `pair`는 `trans_trans`를 부르고, `inT`·`inL`·`inR`은 자식 귀납가정 `ih`를 해당 합동 보조정리에 바로 넘긴다.

*정리 4.5 (규칙의 건전성).* $`u⟶v`이면 $`u≈v`이다.

_증명._ 정리 3.2처럼 $`u⟶v`의 유도에 대한 규칙 귀납으로 증명한다. 규칙마다 경우가 하나이고, 전제마다 귀납가정이 하나다.

_경우 Pair._ 보조정리 4.3이 $`T(T(d))≈d`를 준다.

_경우 InT, InL, InR._ 귀납가정은 $`u≈v`이고, 보조정리 4.4의 (ⓐ), (ⓑ), (ⓒ)가 각각 $`T(u)≈T(v)`, $`u+r≈v+r`, $`l+u≈l+v`를 준다. □

# Lean에서 규칙과 동치
%%%
tag := "rules-in-lean"
%%%

Lean에서 규칙 네 개는 귀납 술어 `Rewrites`의 생성자 `pair`, `inT`, `inL`, `inR`이고, 3장의 `Evaluates`와 같은 형식이다. 전제는 인자가 되고 결론은 타입이 된다. `inL`의 `r`과 `inR`의 `l`은 전제에 나오지 않으므로 명시 인자다.

```lean (name := Rewrites)
inductive Rewrites : Expr → Expr → Prop where
  | pair (d : Expr) : Rewrites (.trans (.trans d)) d
  | inT {u v : Expr} : Rewrites u v → Rewrites (.trans u) (.trans v)
  | inL {u v : Expr} (r : Expr) : Rewrites u v → Rewrites (.add u r) (.add v r)
  | inR (l : Expr) {u v : Expr} : Rewrites u v → Rewrites (.add l u) (.add l v)
```

규칙이 함수가 아니라 관계인 것은 위치를 정하지 않기 때문이다. 한 식에서 여러 걸음이 출발할 수 있고, 건전성은 어느 걸음을 고르든 성립해야 한다. 위치를 정하는 함수는 §5.1의 최적화기다. 손으로 쓴 유도는 생성자로 만든 항이 되고, Lean이 결론에서 밑줄을 채운다.

```lean (name := derivations)
example : Rewrites bigE sumExpr := .pair _

example : Rewrites (.add (.lit B) (.trans (.trans (.var "x")))) swapExpr :=
  .inR _ (.pair _)

example : Rewrites (.trans (.trans (.trans (.var "x")))) (.trans (.var "x")) := .pair _

example : Rewrites (.trans (.trans (.trans (.var "x")))) (.trans (.var "x")) :=
  .inT (.pair _)
```

`.inR _ (.pair _)`에서 첫 밑줄은 왼쪽 식 $`⟨B⟩`이고 둘째 밑줄은 $`d=x`다. 마지막 두 예는 같은 판단의 서로 다른 항으로, §4.2의 두 위치다.

보조정리 4.3은 임의의 `ρ`에서 `eval ρ (T (T d)) = eval ρ d`를 증명한다.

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

`simp only [eval]`은 두 전치를 펼쳐 목표에서 `eval ρ d`를 `do` 블록 두 겹으로 감싼다. `cases eval ρ d with`는 변수가 아니라 계산된 값으로 경우를 나누고, 목표에서 그 식이 나타난 자리를 모두 바꾼다. 성공 가지에서는 `do` 블록이 `ok` 위에서 계산된다. `change`는 목표를 이 꼴로 다시 적는데, 두 꼴은 정의상 같다. 그러면 `rw`가 정리 1.5를 쓸 수 있다.

보조정리 4.4의 각 부분은 `simp only [eval, h ρ]` 한 줄이다. 이 줄은 `eval`을 펼치고 `h ρ`로 `eval ρ u`를 `eval ρ v`로 바꾼다. (ⓒ)의 두 경우는 따로 다룰 필요가 없다. 펼친 뒤의 양변은 `u` 또는 `v`의 결과가 나오는 자리에서만 다르기 때문이다.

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

정리 4.5의 증명에서 `induction h with`는 생성자마다 목표를 하나 만든다. 각 목표는 두 보조정리 중 하나로 닫힌다.

```lean (name := Rewrites_sound)
theorem Rewrites.sound {u v : Expr} (h : Rewrites u v) : u ≈ v := by
  induction h with
  | pair d => exact trans_trans d
  | inT _ ih => exact congr_trans ih
  | inL r _ ih => exact congr_addL r ih
  | inR l _ ih => exact congr_addR l ih
```

표는 경우마다의 목표다. In 경우마다 있는 전제 `step : Rewrites …`는 귀납가정만 쓰므로 표에서 뺐다. Lean은 전제의 이름 `u`, `v`에 단검표를 붙이고 `Expr.add l u`를 `l.add u`로 적는다. 표에서는 단검표를 뺐다.

:::table +header
*
  * 경우
  * 귀납가정
  * 목표
  * 닫는 항
*
  * `pair d`
  * 없음
  * `⊢ d.trans.trans ≈ d`
  * `trans_trans d`
*
  * `inT`
  * `ih : u ≈ v`
  * `⊢ u.trans ≈ v.trans`
  * `congr_trans ih`
*
  * `inL r`
  * `ih : u ≈ v`
  * `⊢ u.add r ≈ v.add r`
  * `congr_addL r ih`
*
  * `inR l`
  * `ih : u ≈ v`
  * `⊢ l.add u ≈ l.add v`
  * `congr_addR l ih`
:::

```lean -show
#guard observe ρD (.add (.lit B) (.trans (.trans (.var "x")))) ==
  .error (.shapeMismatch (2, 3) (3, 1))
#guard observe ρA (.add (.add (.lit B) (.lit D)) (.trans (.trans (.var "x")))) ==
  .error (.shapeMismatch (2, 3) (3, 1))
#guard observe ρA (.add (.add (.lit B) (.lit D)) (.var "x")) ==
  .error (.shapeMismatch (2, 3) (3, 1))
```

# 문맥과 여러 걸음
%%%
tag := "contexts-and-steps"
%%%

세 In 규칙은 뿌리에서 지운 쌍까지 내려가는 길을 한 겹씩 기록한다. 그 길을 구멍 있는 식으로 적으면 한 걸음을 다르게 읽을 수 있다. 이어서 걸음을 이으면 고쳐 쓰기 열 전체의 건전성을 얻는다.

*정의 4.6 (문맥과 채우기).* *문맥*은 구멍 $`□` 하나가 있는 식이며 $`C ::= □ \mid T(C) \mid C+e \mid e+C`로 정한다. 채우기 $`C[u]`는 구멍에 식 $`u`를 넣는다.

예컨대 $`C=⟨B⟩+T(□)`이면 $`C[T(x)]=⟨B⟩+T(T(x))`이고 $`C[x]=⟨B⟩+T(x)`다. Lean에서 문맥은 귀납 타입이고 $`C[u]`는 `plug C u`다.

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

*정리 4.7 (규칙의 문맥 형태).* (a) $`u⟶v`일 필요충분조건은 어떤 문맥 $`C`와 식 $`d`에 대해 $`u=C[T(T(d))]`이고 $`v=C[d]`인 것이다. (b) $`u≈v`이면 모든 문맥 $`C`에 대해 $`C[u]≈C[v]`이다.

_증명._ (a) 규칙에서 문맥으로는 규칙 귀납을 쓴다. Pair는 $`C=□`를 준다. InT 경우에는 귀납가정이 전제의 $`C'`를 주고 $`C=T(C')`이다. InL과 InR은 $`C=C'+r`과 $`C=l+C'`를 준다. 문맥에서 규칙으로는 $`C`에 대한 귀납을 쓴다. 구멍은 Pair이고, 한 겹마다 InT, InL, InR을 하나 더한다. (b) $`C`에 대한 귀납을 쓴다. 구멍은 가정 그대로이고, 한 겹마다 귀납가정에 보조정리 4.4의 (ⓐ), (ⓑ), (ⓒ)를 쓴다. □

정리 4.7 (b)와 보조정리 4.3을 합치면 $`C[T(T(d))]≈C[d]`이고, 이는 정리 4.5를 문맥으로 읽은 것이다. §4.2의 유도 $`⟨B⟩+T(T(x))⟶⟨B⟩+x`는 $`C=⟨B⟩+□`, $`d=x`다. $`T(T(T(x)))⟶T(x)`의 두 유도는 $`C=□,\ d=T(x)`와 $`C=T(□),\ d=x`다.

(a)의 Lean 증명은 종이 증명을 따른다. 진술을 푸는 전술이 셋 쓰인다. `constructor`는 `↔`를 두 방향으로 나눈다. `obtain`은 귀납가정의 `∃`와 `∧`를 푼다. `rintro`는 가정을 받으면서 바로 풀고, `rfl` 패턴으로 두 등식을 대입한다.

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

```lean
example : ∃ (C : Ctx) (d : Expr),
    Expr.add (.lit B) (.trans (.trans (.var "x"))) = plug C (.trans (.trans d)) ∧
    swapExpr = plug C d := ⟨.addR (.lit B) .hole, .var "x", rfl, rfl⟩
```

```lean (name := congr_ctx)
theorem congr_ctx (C : Ctx) {u v : Expr} (h : u ≈ v) : plug C u ≈ plug C v := by
  induction C with
  | hole => exact h
  | trans c ih => exact congr_trans ih
  | addL c r ih => exact congr_addL r ih
  | addR l c ih => exact congr_addR l ih
```

한 걸음은 쌍 하나를 지운다. 여러 쌍을 지우려면 걸음을 잇는다.

*정의 4.8 (여러 걸음).* $`v`가 $`u`에서 0번 이상의 걸음으로 나오면 $`u⟶^{*}v`이다. 곧 $`e⟶^{*}e`이고, $`u⟶v`이고 $`v⟶^{*}w`이면 $`u⟶^{*}w`이다.

*따름정리 4.9 (여러 걸음의 건전성).* $`u⟶^{*}v`이면 $`u≈v`이다.

_증명._ 걸음 열에 대한 귀납이다. 0걸음은 반사성이다. 한 걸음 뒤에 열이 이어지면 정리 4.5와 귀납가정을 추이성으로 잇는다. □

Lean에서 `Steps`는 이 두 규칙을 가진 귀납 술어이고, `Steps.sound`가 그 증명이다.

```lean (name := Steps)
inductive Steps : Expr → Expr → Prop where
  | refl (e : Expr) : Steps e e
  | step {u v w : Expr} : Rewrites u v → Steps v w → Steps u w

theorem Steps.sound {u v : Expr} (h : Steps u v) : u ≈ v := by
  induction h with
  | refl e => exact equiv_refl e
  | step r _ ih => exact equiv_trans r.sound ih
```

§4.2에서 $`T(T(x))+T(T(y))`의 한 걸음 결과 둘은 서로 다른 식이었다. `two_results_differ`는 `intro h; cases h`로 이를 증명한다. 두 덧셈의 왼쪽 피연산자가 서로 다른 생성자로 시작하므로 등식에 남는 경우가 없다. 그래도 마지막 두 예처럼 두 길은 두 걸음 만에 $`x+y`에 이른다. 길이 다시 만나는 것은 이 식에서 성립하는 사실이고, 모든 재작성 체계에 대한 정리가 아니다(§5.5.2).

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

# 더 나아가기
%%%
tag := "ch04-going-further"
%%%

본문은 따름정리 4.9에서 끝난다. 이 절은 정의 4.1을 경계에서 시험하고, 잘못 쓴 규칙을 보고, 역전으로 재작성을 거꾸로 읽고, Lean 점 표기의 함정을 짚는다.

## 동치의 경계 사례 네 가지
%%%
tag := "strange-equivalences"
%%%

읽기 전에 각 진술이 참인지 종이에 예측하고, 이유를 한 줄씩 적어 보자.

1. $`T(⟨B⟩+⟨D⟩)≈⟨B⟩+⟨D⟩`
1. $`x+⟨B⟩≈⟨B⟩+x`
1. $`T(x)+T(y)≈T(x+y)`
1. $`⟨Z_{0×3}⟩≈⟨Z_{0×0}⟩`. 여기서 $`Z_{r×c}`는 $`r×c` 행렬이고, 행이 0개이면 원소가 없다.

*1은 참이다.* $`⟨B⟩+⟨D⟩`는 모든 환경에서 $`\mathrm{mismatch}(2×3,\,3×1)`로 실패하고, 전치는 그 오류를 전달한다. 전치 하나를 지우는 것은 일반적으로 틀리지만 여기서는 우연히 결과를 지킨다. 정의를 펼치면 양변이 같은 항이 되므로 증명은 `rfl`이다.

```lean (name := strange1)
theorem strange1 :
    Expr.trans (.add (.lit B) (.lit D)) ≈ Expr.add (.lit B) (.lit D) :=
  fun _ => rfl
```

*2는 거짓이다.* §4.1에서 보았듯이 $`ρ_D`의 두 오류는 모양을 반대 순서로 적는다.

*3은 거짓이다.* $`ρ_A`에서 왼쪽은 $`τ(A)`(3×2)와 $`τ(D)`(1×3)를 더하다 $`\mathrm{mismatch}(3×2,\,1×3)`으로 실패한다. 오른쪽에서는 $`A+D`가 $`\mathrm{mismatch}(2×3,\,3×1)`로 실패하고 전치가 그것을 전달한다. 둘 다 실패하지만 오류가 다르다.

```lean (name := strange3)
def distLeft : Expr := .add (.trans (.var "x")) (.trans (.var "y"))
def distRight : Expr := .trans (.add (.var "x") (.var "y"))

theorem not_equiv_dist : ¬ distLeft ≈ distRight :=
  not_equiv_of_observe (ρ := ρA) (by decide)
```

표처럼 다른 입력에서는 다르게 동작한다.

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

두 입력이 모두 $`r×c`이면 양변이 모두 $`c×r` 행렬로 성공하고, $`(i,j)` 원소는 $`x[j,i]+y[j,i]`다. 모양 $`p`와 $`q`가 다르면 전치한 모양 $`p^{⊤}`와 $`q^{⊤}`도 다르다. 그러면 왼쪽은 $`\mathrm{mismatch}(p^{⊤},q^{⊤})`로, 오른쪽은 $`\mathrm{mismatch}(p,q)`로 실패한다. 두 오류는 두 입력이 모두 정사각일 때만 같다. 그러므로 덧셈에 전치를 분배하는 규칙은 정의 4.1 아래에서 건전하지 않다. 정의는 오류 속의 모양까지 약속한다.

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

*4는 거짓이다.* 두 행렬 모두 빈 행 목록으로 출력되지만, 열의 수 3과 0은 값의 일부다. 문맥도 둘을 가른다. $`⟨Z_{0×3}⟩+⟨Z_{0×3}⟩`는 $`0×3` 행렬로 성공하고, $`⟨Z_{0×3}⟩+⟨Z_{0×0}⟩`는 $`\mathrm{mismatch}(0×3,\,0×0)`으로 실패한다.

```lean (name := zeroRows)
def Z03 : Matrix := ⟨0, 3, fun i _ => i.elim0⟩
def Z00 : Matrix := ⟨0, 0, fun i _ => i.elim0⟩

theorem not_equiv_zero : ¬ Expr.lit Z03 ≈ Expr.lit Z00 :=
  not_equiv_of_observe (ρ := ρA) (by decide)
```

```lean -show
example : Chapter04.swapExpr = Chapter02.swapExpr := rfl
example : Chapter04.Z03 = Chapter02.Z03 := rfl
example : Chapter04.Z00 = Chapter02.Z00 := rfl

#guard toRows Z03 == toRows Z00
#guard observe ρA (.add (.lit Z03) (.lit Z03)) == .ok ((0, 3), [])
#guard observe ρA (.add (.lit Z03) (.lit Z00)) == .error (.shapeMismatch (0, 3) (0, 0))
```

정의 4.1은 값보다 많은 것을 비교한다. 오류가 있는지, 오류 속 모양의 순서, 빈 행렬의 모양까지 비교한다.

## 잘못 쓴 규칙
%%%
tag := "wrong-rule"
%%%

Pair를 $`T(d)⟶d`로 잘못 적었다고 하자. 이 규칙의 한 걸음은 그 아래에 무엇이 있든 바깥 전치 한 겹을 지운다. 이 규칙 하나만으로도 건전성의 반례가 나온다. §5.4의 함수 `badDrop`은 최적화기가 방문한 전치마다 같은 잘못을 한다. $`ρ_A`에서 $`d=x`이면 왼쪽 값은 3×2 행렬 $`τ(A)`, 오른쪽 값은 2×3 행렬 $`A`이므로 정리 4.5의 Pair 경우가 무너진다. 증명하기 전에 규칙을 소리 내어 읽으면 이런 실수를 잡는다.

Lean도 이 실수를 잡는다. `BadRewrites`에는 잘못된 규칙 하나만 있다. 이것이 건전하다면 $`d=x`로 적용해 $`T(x)≈x`를 얻는데, $`ρ_A`에서 두 관찰이 다르다.

```lean (name := badPair)
inductive BadRewrites : Expr → Expr → Prop where
  | pair (d : Expr) : BadRewrites (.trans d) d

theorem BadRewrites.not_sound : ¬ ∀ {u v : Expr}, BadRewrites u v → u ≈ v := by
  intro h
  exact not_equiv_of_observe (ρ := ρA) (by decide) (h (BadRewrites.pair (.var "x")))
```

## 결과가 하나뿐인 한 걸음
%%%
tag := "one-result"
%%%

역전은 3장에서처럼 어떤 규칙이 판단을 끝낼 수 있는지 거꾸로 읽는다. 왼쪽이 변수인 판단을 끝내는 규칙은 없다. 규칙의 왼쪽은 `.trans (.trans d)`, `.trans u`, `.add u r`, `.add l u` 꼴뿐이다. 그래서 `nomatch h`가 `h : Rewrites (.var x) v`를 경우 없이 닫는다. 연습 [C04-CONTEXT](chapter-04/index.html#C04-CONTEXT)(문맥으로 읽기)가 이 보조정리를 쓴다.

```lean (name := leaf_stuck)
theorem leaf_stuck (x : String) (v : Expr) : ¬ Rewrites (.var x) v :=
  fun h => nomatch h
```

$`T(u)`에서 출발한 걸음은 Pair로 끝나거나 InT로 끝난다. Pair이면 $`u=T(d)`이고 결과는 $`d`다. InT이면 결과는 $`u⟶w`인 $`T(w)`다. `rewrites_trans_inv`는 이 두 갈래를 논리합으로 적는다. `pair` 가지에서 `d` 대신 `_`를 쓰는 것은 `cases`가 첨자 $`v=d`를 풀면서 `d`를 `v`에 합치기 때문이다.

```lean (name := rewrites_trans_inv)
theorem rewrites_trans_inv {u v : Expr} (h : Rewrites (.trans u) v) :
    (∃ d, u = .trans d ∧ v = d) ∨ (∃ w, v = .trans w ∧ Rewrites u w) := by
  cases h with
  | pair _ => exact .inl ⟨_, rfl, rfl⟩
  | inT h₁ => exact .inr ⟨_, rfl, h₁⟩
```

이 역전을 세 번 쓰면 $`T(T(T(x)))`에서 출발한 모든 걸음이 $`T(x)`를 낸다는 것을 보일 수 있다. Pair는 바로 $`T(x)`를 준다. InT는 $`T(T(x))`에 대한 둘째 역전으로 이어지고, 거기서 Pair는 다시 $`T(x)`를 주고 InT는 $`T(x)`로 이어진다. 그곳에서 Pair는 $`x=T(d)`를 요구하고, InT는 잎 $`x`에서 출발한 걸음을 요구한다. `rcases`는 논리합을 나누고 존재 명제를 한 번에 푼다.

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

결과가 하나뿐인 것은 이 식의 특별한 성질이다. $`T(T(x))+T(T(y))`에서는 결과가 위치에 따라 달라진다.

## 진술 속의 점 표기
%%%
tag := "dot-notation"
%%%

`.trans (.trans d) ≈ .var x`처럼 `≈`의 양변이 모두 점으로 시작하면 Lean은 타입을 정하지 못한다. 이때의 오류는 “Invalid dotted identifier notation: The expected type of `.trans` could not be determined”다. 한쪽에 `Expr.`를 쓰면 타입이 정해진다. `trans_trans`와 `congr_trans`가 `Expr.trans`로 시작하는 이유다. 목표 `u ≈ v`는 정의상 `∀ ρ, …`로 펼쳐지므로 `≈`를 먼저 펼치지 않아도 `intro ρ`가 동작한다.

# 요약
%%%
tag := "ch04-summary"
number := false
%%%

이 장의 번호 붙은 정의와 정리:

:::table +header
*
  * 번호
  * 진술
  * Lean 이름
*
  * 정의 4.1
  * 두 식이 모든 환경에서 같은 값이나 같은 첫 오류를 내면 동치다.
  * `Equiv` (`≈`), `equiv_refl`, `equiv_symm`, `equiv_trans`
*
  * 정의 4.2
  * 규칙 네 개가 한 자리에서 이웃한 전치 쌍 하나를 지운다.
  * `Rewrites`
*
  * 보조정리 4.3
  * $`T(T(d))≈d`.
  * `trans_trans`
*
  * 보조정리 4.4
  * 부분식을 동치인 식으로 바꾸면 전체도 동치다.
  * `congr_trans`, `congr_addL`, `congr_addR`
*
  * 정리 4.5
  * 고쳐 쓴 걸음마다 결과가 그대로다.
  * `Rewrites.sound`
*
  * 정의 4.6
  * 구멍 하나인 문맥과 구멍 채우기.
  * `Ctx`, `plug`
*
  * 정리 4.7
  * 한 걸음은 문맥 안에서 쌍을 지우는 일이고, 동치는 모든 문맥에서 성립한다.
  * `rewrites_iff_ctx`, `congr_ctx`
*
  * 정의 4.8, 따름정리 4.9
  * 0번 이상의 걸음과 그 건전성.
  * `Steps`, `Steps.sound`
:::

이 장의 Lean 구성 요소, 절 순서대로. 마지막 칸은 이 장에서 새로 나왔는지, 앞 장의 것을 새로 응용했는지를 적는다.

:::table +header
*
  * 구성 요소
  * 하는 일
  * 구분
*
  * `instance : HasEquiv Expr`
  * `Equiv`를 코어 표기 `≈`에 잇는다.
  * 새로 나옴
*
  * 증명으로 쓰는 `fun ρ => …`
  * `∀ ρ`로 시작하는 진술을 환경에서 증명으로 가는 함수로 증명한다.
  * 새로 나옴
*
  * `h ρ`의 `.symm`, `.trans`
  * `fun ρ` 안에서 환경 하나의 등식을 뒤집고 잇는다.
  * 3장, §4.1에서 응용
*
  * `Except.map`
  * 성공값에만 함수를 적용하고 오류는 그대로 넘긴다.
  * 새로 나옴
*
  * `cases t with`, `t`는 계산된 값
  * `t`의 결과로 경우를 나누고 목표의 `t`를 모두 바꾼다.
  * 2장, §4.4에서 응용
*
  * `change`
  * 목표를 정의상 같은 꼴로 다시 적어 `rw`가 맞출 수 있게 한다.
  * 새로 나옴
*
  * `simp only [eval, h ρ]`
  * 정의를 펼치고 가정으로 고쳐 쓰는 일을 한 번에 한다.
  * 0장, §4.4에서 응용
*
  * `constructor`, `obtain`
  * `↔`를 두 방향으로 나누고, `∃`와 `∧`를 푼다.
  * 0장, §4.5에서 응용
*
  * `rintro`
  * 받으면서 바로 푼다.
  * 새로 나옴
*
  * `refl`과 `step`을 가진 `inductive Steps`
  * 0번 이상의 걸음: 한 걸음 관계의 반사·추이 폐포.
  * 새로 나옴
*
  * `nomatch h`
  * 어떤 생성자도 `h`를 만들 수 없을 때 목표를 닫는다.
  * 새로 나옴
*
  * `rcases`
  * 논리합을 나누고 존재 명제를 한 번에 푼다.
  * 새로 나옴
*
  * `.inl`, `.inr`
  * `Or.inl`, `Or.inr`처럼 `∨`의 어느 한쪽을 만든다.
  * 0장, §4.6.3에서 응용
:::

마지막 명령은 정리 4.5가 기대는 공리를 나열한다. 둘 다 Lean 코어의 표준 공리이고, 증명에 `sorry`가 남으면 `sorryAx`가 더해진다.

```lean (name := axioms)
#print axioms Rewrites.sound
```

```leanOutput axioms
'Chapter04.Rewrites.sound' depends on axioms: [propext, Quot.sound]
```

::::proofExercise "칠판 종합 연습 — 왜 x + y와 y + x는 의미 동치가 아닌가"
모양이 맞는 정수 행렬 덧셈이 `a + b = b + a`를 만족한다는 이유만으로 최적화기에 교환 규칙 `swapAdd : l + r ⟶ r + l`을 넣었다고 하자. `x + y ≈ y + x`를 서로 다른 두 방식으로 반박하는 반례 환경을 제시하라. (1) 덧셈 하나에서 `EvalError` 오류 안의 모양 순서가 뒤집히는 예, (2) 더 큰 식 `(x + z) + (y + z)`에서 바깥 덧셈을 뒤집었을 때 보고되는 부분식 오류 자체가 바뀌는 예.

1. `x ↦ D`($`3\times 1`), `y ↦ B`($`2\times 3`)인 환경 `ρ`에서 `eval ρ (x + y)`는 `.error (.shapeMismatch (3, 1) (2, 3))`을 내지만 `eval ρ (y + x)`는 `.error (.shapeMismatch (2, 3) (3, 1))`을 내어 `EvalError` 안의 모양 불일치 쌍 순서가 뒤바뀐다!
2. `x ↦ A`($`2\times 3`), `y ↦ τ(A)`($`3\times 2`), `z ↦ D`($`3\times 1`)로 두면 `(x + z) + (y + z)`는 왼쪽에서 먼저 실패해 `.shapeMismatch (2, 3) (3, 1)`을 내지만, 바깥 덧셈을 교환한 `(y + z) + (x + z)`는 `y + z`에서 먼저 실패해 `.shapeMismatch (3, 2) (3, 1)`을 낸다. 덧셈 교환은 두 경우 모두 첫 오류 보존을 깨뜨린다.
::::

# 더 읽을거리
%%%
tag := "ch04-further"
number := false
%%%

* 자매 교재 _Programming Languages_, 온라인판, [6장 「Program Equivalence and Congruence」](https://maokami.github.io/programming-languages/chapter-06/index.html), §6.1 「When are two programs the same?」, §6.4 「Congruence: replacement in any position」, §6.5 「Three notions of sameness」 (2026-12-19 열람). 명령형 언어에서 동치, 문맥, 합동을 다룬다.
* Anne Baanen, Alexander Bentkamp, Jasmin Blanchette, Xavier Généreux, Johannes Hölzl, Jannis Limperg, [_The Hitchhiker's Guide to Logical Verification_](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf), 2026 데스크톱판, §6.3 「Rule Induction」, §10.1 「Hoare Triples」, §11.8 「Application to Program Equivalence」. Lean의 규칙 귀납, §4.6.1의 바탕이 된 “bizarre but interesting” 삼중쌍, 프로그램 동치의 합동 규칙을 다룬다.

# 연습
%%%
tag := "ch04-exercises"
number := false
%%%

본문의 정의를 바로 써 보는 손계산·반례·짧은 Lean 증명이다. 풀기 전에 종이에 먼저 적어 보자. 시작 파일을 복사하고 검사기를 실행하는 방법은 [1장 연습](chapter-01/index.html#ch01-exercises) 머리의 안내와 같다.

## C04-CONTEXT · 문맥으로 읽기 ★★
%%%
tag := "C04-CONTEXT"
%%%

정리 4.7은 유도를 문맥 $`C`와 식 $`d`의 쌍으로 읽는다. §4.5의 예와 다른 두 식에서 이 쌍을 구한다.

1. $`T(⟨B⟩+T(T(x)))`에서 지우는 쌍은 덧셈의 오른쪽 피연산자 안에 있고, 그 덧셈 전체가 전치 한 겹 아래에 있다. 문맥 `ctxN`과 식 `dN`을 정하고(`ex2a`) 같은 판단의 유도 항도 쓴다(`ex2a_rewrites`).
1. $`T(T(y))+T(T(T(x)))`에는 규칙을 적용할 위치가 셋이다. 위치마다 문맥과 식의 쌍(`ctxL`과 `dL`, `ctxR`과 `dR`, `ctxI`와 `dI`)을 쓰고(`ex2b`), 한 걸음 뒤의 식이 몇 가지인지 센다. 오른쪽의 두 위치는 같은 식을 내고(`ex2b_same`), 왼쪽 위치는 다른 식을 낸다(`ex2b_differ`).
1. $`T(x)+T(y)`는 어떤 식으로도 더 고칠 수 없다. 이를 역전으로 보인다(`ex2c`).

```
cp -n exercises/04/C04-CONTEXT.lean MyC04Context.lean
python3 check_exercise.py C04-CONTEXT MyC04Context.lean
```

힌트: 문맥은 뿌리에서 구멍까지 내려가는 길이다. `ex2c`에서는 `intro h`로 가정을 받는다. `cases h` 한 번이 `inL`과 `inR`을 남기고, 안쪽에서 `cases`를 한 번 더 하면 변수에서 출발한 걸음이 남는다. 이것은 §4.6.3의 `leaf_stuck`이 배제한다.

[풀이 ↓](chapter-04/index.html#sol-C04-CONTEXT)

## C04-PROBE · 결함을 드러내는 입력 ★
%%%
tag := "C04-PROBE"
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
cp -n exercises/04/C04-PROBE.lean MyC04Probe.lean
python3 check_exercise.py C04-PROBE MyC04Probe.lean
```

힌트: `dupLeft`를 적용한 식은 $`x+x`다. $`A+y`와 $`A+A`는 언제 같은 모양으로 성공하고, 언제 한쪽만 성공하는가?

[풀이 ↓](chapter-04/index.html#sol-C04-PROBE)

# 과제
%%%
tag := "ch04-homework"
number := false
%%%

언어와 규칙을 넓히는 과제다. 시작 파일을 복사하고 검사하는 방법은 연습과 같다.

## C04-WRAP · 변수마다 전치 두 개 ★★
%%%
tag := "C04-WRAP"
%%%

`wrapVars`는 모든 변수 잎을 전치 두 개로 감싸 $`T(T(x))`로 바꾼다.

1. `Steps`로 결과가 원래 식에 돌아옴을 보인다(`wrap_steps`). 시작 파일은 [C05-REACH](chapter-05/index.html#C05-REACH)의 두 보조정리와 같은 내용인 `steps_trans_congr`, `steps_add_congr`를 준다.
1. 의미 동치 `wrap_equiv`는 그 결과에서 따라 나온다. 규칙의 말로 무엇이 일어났는지 한 문장으로 적는다.

```
cp -n exercises/04/C04-WRAP.lean MyC04Wrap.lean
python3 check_exercise.py C04-WRAP MyC04Wrap.lean
```

힌트: 변수 가지에서는 Pair를 한 번 쓰는 열 `.step (.pair _) (.refl _)`이면 된다. 나머지 가지에서는 주어진 보조정리에 귀납가정을 넣는다.

[풀이 ↓](chapter-04/index.html#sol-C04-WRAP)

# 풀이
%%%
tag := "ch04-solutions"
number := false
%%%

## C04-CONTEXT · 문맥으로 읽기
%%%
tag := "sol-C04-CONTEXT"
%%%

$`T(⟨B⟩+T(T(x)))`의 구멍은 덧셈의 오른쪽 안이고, 그 위에 $`T`가 한 겹 있다. $`C=T(⟨B⟩+□)`, $`d=x`다. 유도 항은 `.inT (.inR _ (.pair _))`이다. 문맥을 바깥에서 안으로 읽은 순서(전치, 덧셈의 오른쪽, 구멍)와 규칙을 안에서 바깥으로 쌓은 순서가 거울이다.

위치는 셋이다. 왼쪽의 쌍은 $`C=□+T(T(T(x)))`, $`d=y`다. 오른쪽 세 겹에서 뿌리의 쌍은 $`C=T(T(y))+□`, $`d=T(x)`이고, 한 겹 안쪽의 쌍은 $`C=T(T(y))+T(□)`, $`d=x`다. 뒤의 둘은 한 걸음 뒤에 같은 식 $`T(T(y))+T(x)`를 내고, 왼쪽 쌍은 다른 식 $`y+T(T(T(x)))`를 낸다. 한 걸음 뒤의 식은 모두 2가지다. 위치는 3곳이지만 결과는 2가지라는 점이 §4.2의 ‘유도’와 ‘결과’의 구별이다.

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

## C04-PROBE · 결함을 드러내는 입력
%%%
tag := "sol-C04-PROBE"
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

## C04-WRAP · 변수마다 전치 두 개
%%%
tag := "sol-C04-WRAP"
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


```lean -show
end Chapter04
```
