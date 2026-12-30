-- English SHA-256: 6267dc145fd2499fb8697c7ac541fe799fcc2a8e8b9da7cc1d6f38979ac2eb7c
-- Terminology SHA-256: 6a762051d6c4ef5d1df93ffa84dc9adf019a06b19c94c8e90e7b5d3061440f45
import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Translations.Ch04

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "최적화기의 정확성: 순회, 보존, 정규형" =>
%%%
tag := "ch05"
file := "chapter-05"
%%%

:::chapterGuide
*이 장에서.* 재작성 규칙을 식을 한 번 방문하는 함수 하나로 바꾸고, 그 함수가 값과 첫 오류를 지킴을 증명하고, 그 출력에 이웃한 두 전치가 남지 않음을 증명한다.

*선수 지식.* 2장과 4장.

*이어지는 내용.* 6장은 컴파일러가 만들어 낼 스택 기계와 명령열을 도입한다.
:::

*Lean 4* · [이 장의 Lean 파일](lean/Ch05.html) · [전체 Lean 소스](lean/index.html) · 모듈 `Chapter05` · 실습·과제 7문항 (`C05-APPLY`–`C05-TERMINATE`)

:::keyTerms
용어 :: 기호 / Lean :: 뜻 :: 첫 등장
순회 :: `walk f e` :: 자식 마디를 먼저 정리한 뒤 `.trans` 마디마다 `f`를 적용하는 상향식 재귀 함수 :: §5.1–5.2
국소 재작성 :: `cancelPair` :: 정리된 자식이 `.trans d`이면 바깥 전치 쌍을 벗기고 아니면 `.trans`를 씌우는 함수 :: §5.1
최적화기 :: $`\mathrm{opt}(e)`, `opt` :: `walk cancelPair`로 정의한 단발 이중 전치 제거 함수 :: §5.1
정규형 :: `NoPair e` :: 식 나무 어디에도 `T(T(_))` 부분식이 남아 있지 않음을 뜻하는 재귀 명제 :: §5.3
멱등성 :: `opt (opt e) = opt e` :: 정규형 출력에 최적화기를 한 번 더 적용해도 식이 그대로 남는 고정점 성질 :: §5.3, `C05-IDEMPOTENT`
:::

실제 최적화기는 규칙을 어디에 쓸지 누가 골라 주기를 기다릴 수 없다. 정해진 순서로 식을 방문하며 자리마다 할 일을 스스로 정하는 프로그램이고, 그 출력을 사람이 손으로 확인하지도 않는다.

*한 번의 순회로 모든 전치 쌍을 지우면서 결과를 지킬 수 있는가?*

4장의 규칙이 이상화된 최적화기라면, 이 장의 함수는 그 최적화기를 프로그램으로 쓴 것이다. 함수를 순회로 정의하고, 모든 환경에서 값과 첫 오류를 지킴을 증명하고(정리 5.3), 그 출력에 이웃한 전치 쌍이 남지 않음을 증명한다(정리 5.5).

:::figureDiagram "ch05-bottom-up-opt"
순회 최적화기 `opt = walk cancelPair`가 의미 동치(`opt_equiv`)와 `NoPair` 정규형(`opt_normal`)을 동시에 달성하는 원리.
:::

:::table +header
*
  * 비교 기준
  * 한 걸음 재작성 관계 (`Rewrites`, 4장)
  * 상향식 순회 최적화기 (`opt = walk cancelPair`, 5장)
*
  * Lean 표현
  * 비결정적 귀납 술어 `Expr → Expr → Prop`
  * 실행 가능한 전체 함수 `Expr → Expr`
*
  * 적용 위치 선택
  * 식 나무 안의 어느 `T(T(d))` 자리든 하나를 선택
  * 자식 마디부터 먼저 방문하는 고정된 후위 순회로 한 번에 결정
*
  * 건전성 보장
  * `Rewrites.sound : u ⟶ v → u ≈ v`
  * `opt_equiv : opt e ≈ e` (매개변수화된 `walk_equiv`로 증명)
*
  * 단순화의 완결성
  * 한 걸음 뒤에도 다른 전치 쌍이 남거나 새 쌍이 생길 수 있음
  * `opt_normal : NoPair (opt e)`이 `T(T(_))` 부분식의 완전 소거를 보장
:::

이 장이 쓰는 앞 장의 결과는 다음과 같다.

:::table +header
*
  * 번호
  * 진술
  * Lean 이름
*
  * 정의 4.1
  * 모든 환경 $`ρ`에서 $`\mathrm{eval}\ ρ\ u=\mathrm{eval}\ ρ\ v`이면 $`u≈v`이다. 이 관계는 반사적·대칭적·추이적이다.
  * `Equiv`, `equiv_refl`, `equiv_symm`, `equiv_trans`
*
  * §4.1
  * 환경 하나 $`ρ`에서 $`u`와 $`v`의 관찰이 다르면 $`u≈v`는 거짓이다.
  * `not_equiv_of_observe`
*
  * 정의 4.2와 4.8
  * 한 걸음은 한 자리에서 쌍 $`T(T(d))` 하나를 지운다. `Steps`는 0번 이상의 걸음이다.
  * `Rewrites`, `Steps`
*
  * 보조정리 4.3
  * $`T(T(d))≈d`.
  * `trans_trans`
:::

```lean -show
namespace Chapter05

open Chapter01 (Matrix shape transpose transpose_twice sample column view toRows)
open Chapter01 (scaleMatrix)
open Chapter02 (Expr Env eval inputs observe Observation EvalError SExpr seval)
open Chapter04
```

실행 예는 4장과 같다. $`ρ_A`에서 식 $`E=T(T(x+⟨B⟩))`는 $`S=A+B`로 $`\mathrm{ok}(S)`를 내고, $`ρ_D`에서는 $`\mathrm{error}(\mathrm{mismatch}(3×1,\,2×3))`를 낸다. Lean에서 $`E`는 `bigE`, $`x+⟨B⟩`는 `sumExpr`이다.

# 모든 쌍을 지우는 한 번의 순회
%%%
tag := "opt-traversal"
%%%

규칙은 어느 쌍을 지울지 정하지 않는다. 함수는 골라야 한다. 가장 단순한 선택은 식을 잎에서 위로 한 번 방문하는 것이다. 전치마다 자식을 먼저 처리하고, 그다음 그 위의 $`T` 한 겹을 어떻게 할지 정한다. 정의를 순회 자체와 전치 한 곳에서의 결정으로 나누어, 결정 부분을 바꿔 끼울 수 있게 한다.

*정의 5.1 (순회와 최적화).* 식에서 식으로 가는 함수 $`f`에 대해, $`\mathrm{walk}\ f`는 리터럴과 변수를 그대로 두고 덧셈의 두 피연산자에는 자기 자신을 적용한다. 전치 $`T(c)`에서는 먼저 $`c'=\mathrm{walk}\ f\ c`를 계산한 뒤 $`f(c')`를 돌려준다. 국소 함수 $`\mathrm{cancelPair}`는 인자가 $`T(d)`이면 $`d`를 돌려주고, 그 밖의 인자에는 $`T`를 씌운다. 최적화기는 $`\mathrm{opt}=\mathrm{walk}\ \mathrm{cancelPair}`이다.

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

`walk`는 첫 인자로 함수를 받는다. 타입 `(f : Expr → Expr)`는 `f`가 식을 식으로 보낸다는 뜻이고, 순회는 그것이 어떤 함수인지 상관하지 않는다. `cancelPair`는 순회가 이미 처리한 자식을 받는다. 그 자식이 $`T`로 시작하면 위에 새로 놓일 $`T`와 쌍을 이루므로 둘 다 사라진다. 그렇지 않으면 $`T`를 다시 씌운다. 표는 식 네 개를 안쪽부터 처리한다.

:::table +header
*
  * 식
  * $`\mathrm{opt}`의 단계, 안쪽부터
  * 결과
*
  * $`T(x)`
  * $`\mathrm{cancelPair}(x)=T(x)`
  * $`T(x)`
*
  * $`T(T(x))`
  * $`T(x)`, 그다음 $`\mathrm{cancelPair}(T(x))=x`
  * $`x`
*
  * $`T(T(T(x)))`
  * $`T(x)`, 그다음 $`x`, 그다음 $`\mathrm{cancelPair}(x)=T(x)`
  * $`T(x)`
*
  * $`E=T(T(x+⟨B⟩))`
  * $`x+⟨B⟩`, 그다음 $`T(x+⟨B⟩)`, 그다음 $`\mathrm{cancelPair}(T(x+⟨B⟩))=x+⟨B⟩`
  * $`x+⟨B⟩`
:::

$`E`에서 덧셈은 두 잎을 그대로 둔다. 안쪽 전치에서 자식 $`x+⟨B⟩`는 덧셈이므로 $`T`를 다시 씌운다. 바깥 전치에서 자식이 $`T`로 시작하므로 쌍을 지운다. Lean은 네 줄을 `rfl`로 계산한다.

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

$`T(T(T(x)))`에 4장의 규칙을 쓰면 어느 쌍을 지우든 $`T(x)`가 되고, 함수도 같은 결과를 낸다. $`\mathrm{opt}(e)`가 언제나 $`e`에서 고쳐 쓰는 걸음으로 닿을 수 있다는 것은 별개의 사실이며 연습 [C05-REACH](chapter-05/index.html#C05-REACH)에서 증명한다. 이 장의 두 정리는 $`\mathrm{opt}`를 직접 다룬다. 결과를 지킨다는 것, 그리고 출력에 쌍이 없다는 것이다.

# 국소 법칙에서 의미 보존으로
%%%
tag := "local-law"
%%%

$`\mathrm{walk}`가 $`f`를 부를 때 자식은 이미 처리되었고, 그 모양에 대해서는 아무것도 알 수 없다. 그러므로 $`f`에 거는 조건은 _모든_ 자식에서 성립해야 한다. 이 조건을 *국소 법칙*이라 부른다. $`f(c)`가 $`T(c)`를 대신해야 한다는 것, 곧 모든 식 $`c`에 대해 $`f(c)≈T(c)`라는 조건이다. 그러면 순회가 이 법칙을 노드 하나에서 나무 전체로 끌어올린다. Lean은 먼저 환경 하나에서 끌어올리기를 증명하므로, 아래 보조정리는 두 부분으로 되어 있다.

*보조정리 5.2 (국소 법칙).* (a) 모든 식 $`c`에 대해 $`\mathrm{cancelPair}(c)≈T(c)`이다. (b) 환경 $`ρ`와, 모든 $`c`에 대해 $`\mathrm{eval}\ ρ\ (f(c))=\mathrm{eval}\ ρ\ (T(c))`를 만족하는 $`f`를 생각하자. 그러면 모든 식 $`e`에 대해 $`\mathrm{eval}\ ρ\ (\mathrm{walk}\ f\ e)=\mathrm{eval}\ ρ\ e`이다.

_증명._ (a) $`c=T(d)`이면 $`\mathrm{cancelPair}(c)=d`이고, 보조정리 4.3과 대칭성이 $`d≈T(T(d))=T(c)`를 준다. 그 밖이면 $`\mathrm{cancelPair}(c)=T(c)`이므로 반사성이다.

(b) $`e`에 대한 구조적 귀납(§2.5)을 쓴다. 잎에서 주장을 증명하고, $`T(c)`와 $`l+r`에서는 자식에 대한 주장을 가정하고 증명한다.

_경우 잎._ $`\mathrm{walk}`가 잎을 그대로 돌려준다.

_경우 $`e=T(c)`._ 귀납가정은 $`\mathrm{eval}\ ρ\ (\mathrm{walk}\ f\ c)=\mathrm{eval}\ ρ\ c`이다. 자식 $`\mathrm{walk}\ f\ c`에서의 국소 법칙이 아래 첫 걸음을 주고, 전치 안의 귀납가정이 둘째 걸음을 준다. 전치의 결과는 자식의 결과에만 달려 있기 때문이다.

$$`\begin{aligned}\mathrm{eval}\ ρ\ (\mathrm{walk}\ f\ (T(c)))&=\mathrm{eval}\ ρ\ (f(\mathrm{walk}\ f\ c))\\&=\mathrm{eval}\ ρ\ (T(\mathrm{walk}\ f\ c))\\&=\mathrm{eval}\ ρ\ (T(c))\end{aligned}`

_경우 $`e=l+r`._ $`\mathrm{walk}\ f\ (l+r)=(\mathrm{walk}\ f\ l)+(\mathrm{walk}\ f\ r)`이다. 두 귀납가정이 각 피연산자의 결과를 $`l`과 $`r`의 결과로 바꾼다. □

*정리 5.3 (의미 보존).* 모든 식 $`c`에 대해 $`f(c)≈T(c)`이면, 모든 식 $`e`에 대해 $`\mathrm{walk}\ f\ e≈e`이다. 특히 $`\mathrm{opt}(e)≈e`이다.

_증명._ 환경 $`ρ`를 하나 고정한다. 가정이 $`ρ`에서 보조정리 5.2 (b)의 국소 법칙을 주므로, $`ρ`에서 $`\mathrm{walk}\ f\ e`와 $`e`의 결과는 같다. $`ρ`는 아무것이나 골랐으므로 $`\mathrm{walk}\ f\ e≈e`이다. $`f=\mathrm{cancelPair}`이면 보조정리 5.2 (a)가 가정이다. □

실행 예에서는 $`\mathrm{opt}(E)=x+⟨B⟩`이므로 정리가 $`E≈x+⟨B⟩`를 준다. 두 식은 $`ρ_A`에서 $`S`를, $`ρ_D`에서 $`\mathrm{mismatch}(3×1,\,2×3)`를 내고, 다른 모든 환경에서도 같은 결과를 낸다.

(b)의 Lean 증명이 `walk_value`다. `induction e with`로 네 생성자에 따라 나눈다. 잎 두 경우는 `rfl`이고, 덧셈 경우는 `simp only [walk, eval]`로 양변을 펼친 뒤 `ihL`과 `ihR`로 고쳐 쓴다. 전치 경우에는 고쳐 쓰기가 두 번 필요하다. 표는 전술마다 그 뒤의 목표를 보인다. 가정 `law`와 `ih`는 내내 그대로다.

:::table +header
*
  * 전술
  * 그 뒤의 목표
*
  * (경우 `trans c ih`의 시작)
  * `⊢ eval ρ (walk f c.trans) = eval ρ c.trans`
*
  * `change eval ρ (f (walk f c)) = (eval ρ c).map transpose`
  * `⊢ eval ρ (f (walk f c)) = Except.map transpose (eval ρ c)`
*
  * `rw [law]`
  * `⊢ Except.map transpose (eval ρ (walk f c)) = Except.map transpose (eval ρ c)`
*
  * `rw [ih]`
  * 양변이 같아지고, `rw`가 `rfl`로 목표를 닫는다.
:::

여기서 `law : ∀ c, eval ρ (f c) = Except.map transpose (eval ρ c)`이다. 또 `ih : eval ρ (walk f c) = eval ρ c`이다. 법칙의 오른쪽은 `eval ρ (.trans c)`를 펼친 것이다. `eval`은 전치를 자식 결과의 `.map transpose`로 보내기 때문이다(정의 2.4).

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

표의 두 걸음은 모두 틀리기 쉽다. `rw`는 정의를 펼치지 않으므로, `change` 없이는 `law`의 패턴 `eval ρ (f ?c)`가 목표에 나타나지 않는다. 순서도 중요하다. `change` 뒤의 목표에서 `walk f c`는 `f`의 인자로만 들어 있으므로, `law`를 쓰기 전에는 `rw [ih]`가 `eval ρ (walk f c)`를 찾지 못한다. `fail_if_success`는 전술을 실행해 그 전술이 실패할 때만 성공하므로, 아래 조각이 두 실패를 기록한다.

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

(a)는 `cancelPair_equiv`다. `cancelPair`의 둘째 절은 전치가 아닌 모든 자식을 받으므로, `cancelPair c`가 계산되려면 먼저 `cases c`로 네 생성자에 따라 나눠야 한다. 정리 5.3은 `walk_equiv`다. 목표 `walk f e ≈ e`는 정의 4.1에 따라 `∀ ρ`로 시작하므로, 증명은 환경마다 `walk_value`를 적용하는 함수 `fun ρ => …`이다. `walk_value f _ e`를 바로 쓰면 타입이 맞지 않는다. 그것은 모든 환경이 아니라 환경 하나의 등식을 증명하기 때문이다. `eval ρ (.trans c)`와 `(eval ρ c).map transpose`는 정의상 같으므로 `law c ρ`가 곧 $`ρ`에서의 국소 법칙이다.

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

이것이 이 장 전체의 구조다. 노드 하나의 법칙을 순회가 나무 전체로, 다시 최적화기로 끌어올린다. 7장은 `opt_equiv`로 최적화한 식을 컴파일해도 원래 식의 결과가 지켜짐을 보인다.

4장의 한 걸음 재작성에서 다단계 컴파일러 패스로 넘어올 때 `walk_value`와 `walk_equiv`에서는 두 불변량이 함께 작동한다. 첫째, 식에는 상태를 바꾸는 부작용이 없으므로 *환경* $`ρ`는 모든 재귀 호출에 바뀌지 않은 채 그대로 전달된다. 그래서 `walk_value`는 *구조적 귀납* 동안 $`ρ` 하나를 고정하고, `walk_equiv`는 바깥에서 `∀ ρ`를 한 번만 묶는다. 둘째, `walk`는 원래 소스의 자식 $`c`가 아니라 이미 변환된 중간 *식 나무* $`c'=\mathrm{walk}\ f\ c`에 `f`를 적용한다. $`T(⟨B⟩+T(T(x)))`에서 바깥 *전치*의 원래 자식은 $`⟨B⟩+T(T(x))`이지만, `cancelPair`가 실제로 받는 인자는 새로 합성된 식 나무 $`⟨B⟩+x`다. `law`를 모든 식 $`c`에 대해 진술해야 앞선 재귀 호출이 새로 만들어 낸 중간 식 나무에도 `law`를 그대로 적용할 수 있다.

# 정규형: 쌍이 남지 않는다
%%%
tag := "no-pair"
%%%

정리 5.3은 쌍이 사라졌다고 말하지 않는다. 입력을 그대로 돌려주는 변환도 같은 결론을 만족한다. ‘쌍이 남지 않는다’는 출력의 구조에 관한 성질이므로 따로 정의하고 따로 증명해야 한다.

그 성질은 출력의 어디에서도 전치가 전치 바로 위에 놓이지 않는다는 것이다. 이는 _모든_ 부분 나무에 관한 조건이다. $`⟨B⟩+T(T(x))`는 뿌리가 덧셈이지만 오른쪽 피연산자에 쌍이 있다. 그래서 정의는 식을 따라 재귀한다.

*정의 5.4 (쌍 없음).* $`\mathrm{NoPair}(e)`는 $`e`에 대한 재귀로 정의한 명제다. 리터럴과 변수에서는 참이다. $`l+r`에서는 $`\mathrm{NoPair}(l)∧\mathrm{NoPair}(r)`이다. $`T(c)`에서는 $`c`가 전치로 시작하지 않고 $`\mathrm{NoPair}(c)`라는 명제다. $`\mathrm{NoPair}(e)`인 식은 쌍 규칙에 대해 *정규형*이다.

예를 들어 $`x+⟨B⟩`와 $`T(x)+T(⟨B⟩)`는 정규형이다. 전치가 변수와 리터럴 위에 놓였기 때문이다. $`T(T(x))`는 정규형이 아니고, 오른쪽 피연산자에서 걸리는 $`⟨B⟩+T(T(x))`도 아니다.

Lean에서 `notTrans`는 ‘전치로 시작하지 않는다’를 말하고, `NoPair`는 값이 명제인 재귀 함수다. 절마다 `True`, `False`, `∧`로 만든 `Prop`을 돌려주므로 정의가 규칙 목록처럼 읽힌다. `notTrans`가 전치에서 `False`를 돌려주는 자리가 바로 쌍이 생길 자리다.

```lean (name := NoPair)
def notTrans : Expr → Prop
  | .trans _ => False
  | _ => True

def NoPair : Expr → Prop
  | .lit _ | .var _ => True
  | .add l r => NoPair l ∧ NoPair r
  | .trans e => notTrans e ∧ NoPair e
```

:::annotatedFormula
$`(\forall c,\; f(c) \approx T(c)) \;\Longrightarrow\; \mathrm{walk}\ f\ e \approx e \qquad\land\qquad \mathrm{NoPair}(c) \;\Longrightarrow\; \mathrm{NoPair}(\mathrm{cancelPair}\ c)`

*의미론적 국소 법칙 (`cancelPair_equiv`)*: `walk_equiv`는 임의의 자식 `c`에 대한 `cancelPair c ≈ .trans c` 하나만 받아 식 나무 `e` 전체의 의미 동치로 끌어올린다.

*구조적 불변식 (`cancelPair_normal`)*: 자식 `c = opt e'`가 이미 `NoPair c`를 만족할 때, `c = .trans d`에서 바깥 `.trans`를 벗겨 `d`를 돌려주어도 `NoPair (.trans d)` 안에 이미 `notTrans d`와 `NoPair d`가 들어 있으므로 `d` 아래에서 숨은 `.trans`가 튀어나오지 않는다!
:::

*증명 전략.* 보조정리 `cancelPair_normal : NoPair c → NoPair (cancelPair c)`를 징검다리로 삼아 식 나무 `e`에 대한 *구조적 귀납*으로 `opt_normal`을 증명한다. 왜 `cancelPair`는 `c = .trans d`일 때 `d` 안을 더 깊게 뒤질 필요가 없는가? 아래에서 위로 올라오는 순회 덕분에 귀납가정 `ih : NoPair (opt e')`이 자식 `c = opt e'`에 대해 이미 성립하기 때문이다. `NoPair (.trans d)`를 풀면 `notTrans d ∧ NoPair d`가 나오며, 그 둘째 성분 `NoPair d`가 곧 `cancelPair (.trans d)`가 돌려준 `d`에 대한 목표 자체다!

*정리 5.5 (출력은 정규형이다).* 모든 식 $`e`에 대해 $`\mathrm{NoPair}(\mathrm{opt}(e))`이다.

_증명._ 먼저, $`\mathrm{NoPair}(c)`이면 $`\mathrm{NoPair}(\mathrm{cancelPair}(c))`이다. $`c=T(d)`이면 $`\mathrm{cancelPair}(c)=d`이고, $`\mathrm{NoPair}(d)`는 $`\mathrm{NoPair}(T(d))`의 뒤쪽 절반이다. 그 밖이면 $`\mathrm{cancelPair}(c)=T(c)`이다. 이때 $`c`는 전치로 시작하지 않고 $`\mathrm{NoPair}(c)`가 성립하므로 $`\mathrm{NoPair}(T(c))`이다.

이제 $`e`에 대한 구조적 귀납을 쓴다. 잎은 정규형이다. $`T(c)`에서는 $`\mathrm{opt}(T(c))=\mathrm{cancelPair}(\mathrm{opt}(c))`이다. 귀납가정이 $`\mathrm{NoPair}(\mathrm{opt}(c))`를 주고, 첫 단계가 그것을 지킨다. $`l+r`에서는 두 귀납가정이 논리곱을 이룬다. □

실제 일은 첫 경우가 한다. 처리된 자식 $`c'=\mathrm{opt}(c)`가 $`T(d)`이면 $`T(c')`가 쌍이 될 것이고, $`\mathrm{cancelPair}`가 그 쌍을 지운다. 귀납가정이 $`c'`에 쌍이 없다고 말하므로 $`d`에도 쌍이 없다. 이 증명은 $`\mathrm{cancelPair}`의 두 절만 쓰고 식의 의미는 쓰지 않는다. 결과의 보존은 별개의 사실인 정리 5.3이다.

구체적인 식으로 보면 $`\mathrm{opt}(⟨B⟩+T(T(T(x))))=⟨B⟩+T(x)`이다. $`\mathrm{NoPair}(⟨B⟩+T(x))`는 리터럴이라 참인 $`\mathrm{NoPair}(⟨B⟩)`와, $`x`가 변수라 참인 $`\mathrm{NoPair}(T(x))`의 논리곱이다. 입력은 정규형이 아니다. ‘$`T(T(x))`는 전치로 시작하지 않는다’가 거짓이기 때문이다.

Lean에서 `cancel_normal`이 첫 단계이고 `opt_normal`이 귀납이다. `h.2`는 `NoPair (.trans d)`의 뒤쪽 절반이다. `⟨True.intro, h⟩`는 계산하면 `True`가 되어 `True.intro`로 증명되는 `notTrans c`와 `NoPair c`의 논리곱을 만든다. `opt_normal`에서 `trivial`은 계산하면 `True`가 되는 잎의 목표를 증명한다.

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

구조적 불변량 `NoPair`가 뿌리만 보지 않고 모든 부분 나무를 재귀적으로 검사해야 했던 이유도 눈여겨보자. 만약 더 약한 술어 `NoRootPair`로 식의 맨 위가 $`T(T(\_))`가 아니라는 점만 검사했다고 하자. $`⟨B⟩+T(T(x))`에서는 오른쪽 피연산자 안에 전치 쌍이 숨어 있는데도 `NoRootPair`가 참이 된다. 더 큰 문제는 `NoRootPair (opt e)`에 대한 *구조적 귀납*이 `trans c` 경우에서 막힌다는 점이다. $`\mathrm{opt}(c)=T(d)`일 때 `cancelPair`는 바깥 층을 벗겨 $`d`를 돌려주지만, $`T(d)`의 뿌리만 아는 약한 *귀납가정*에는 $`d` 자체가 이중 *전치*로 시작하는지에 관한 정보가 전혀 들어 있지 않다. 불변량을 `NoPair`로 강화하면 `NoPair (.trans d)` 안에 `notTrans d`와 `NoPair d`가 함께 담기므로, `cancel_normal`의 `trans d` 가지를 `exact h.2` 한 걸음으로 닫을 수 있다.

```lean -keep
def NoRootPair : Expr → Prop
  | .trans (.trans _) => False
  | _ => True

example : NoRootPair (.add (.lit B) (.trans (.trans (.var "x")))) := trivial

example : ¬ NoPair (.add (.lit B) (.trans (.trans (.var "x")))) :=
  fun h => h.2.1
```

같은 귀납으로 사실 하나가 더 나온다. $`\mathrm{NoPair}(e)`이면 $`\mathrm{opt}(e)=e`이다. 정리 5.5와 합치면 $`\mathrm{opt}(\mathrm{opt}(e))=\mathrm{opt}(e)`이므로, 최적화기를 한 번 더 돌려도 아무것도 바뀌지 않는다. 이 성질이 *멱등성*이다. 둘 다 연습 [C05-IDEMPOTENT](chapter-05/index.html#C05-IDEMPOTENT)에서 증명한다.

# 두 성질이 모두 필요하다
%%%
tag := "two-properties"
%%%

정리 하나만으로는 잘못된 최적화기를 걸러 내지 못한다. 변환 세 개가 이를 보인다. $`\mathrm{unchanged}(e)=e`는 입력을 그대로 돌려준다. $`\mathrm{walk}\ T`는 전치마다 $`T`를 다시 씌우므로 입력을 다시 짓는다. $`\mathrm{walk}\ \mathrm{badDrop}`은 국소 함수 $`\mathrm{badDrop}(c)=c`를 써서 순회가 방문하는 전치를 모두 버린다.

:::table +header
*
  * 변환
  * 정리 5.3 (의미 보존)
  * 정리 5.5 (정규형)
*
  * $`\mathrm{unchanged}`, $`\mathrm{walk}\ T`
  * 성립
  * 실패: $`T(T(x))`가 남는다.
*
  * $`\mathrm{walk}\ \mathrm{badDrop}`
  * 실패: $`T(x)`가 $`x`가 된다.
  * 성립: 전치가 하나도 남지 않는다.
*
  * $`\mathrm{opt}`
  * 성립
  * 성립
:::

첫 줄은 의미를 지키지만 구조를 갖추지 못한다. $`e=T(T(x))`이면 출력은 $`e`이고, $`\mathrm{NoPair}(e)`의 앞쪽 절반 $`\mathrm{notTrans}(T(x))`가 거짓이다. 둘째 줄은 구조를 갖추지만 의미를 잃는다. 출력에 전치가 하나도 없으므로 정규형이다. 대신 정리 5.3의 _가정_을 어긴다. $`ρ_A`에서 $`\mathrm{badDrop}(x)`의 값은 2×3 행렬 $`A`이고 $`T(x)`의 값은 3×2 행렬 $`τ(A)`이다. 법칙이 깨지면 결론도 깨져서, $`\mathrm{walk}\ \mathrm{badDrop}\ (T(x))=x`는 $`T(x)`와 동치가 아니다. 두 결함이 서로 다른 정리를 어기므로 이 장은 정리 두 개를 증명한다.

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

생성자 `Expr.trans`는 그 자체로 함수 `Expr → Expr`이므로, `walk Expr.trans`는 그것을 국소 함수로 넘긴다. `unchanged_not_normal`은 `fun h => h.1`이다. `h : NoPair (T (T x))`의 앞쪽 절반은 `notTrans (T x)`, 곧 `False`이다. `badDrop_normal`은 정리 5.5와 같은 꼴이지만, 전치 경우에 `badDrop`이 인자를 그대로 돌려주므로 귀납가정이 이미 목표다. `not_equiv_of_observe`는 §4.1의 도구다.

결함은 잘못 고른 입력 뒤에 숨을 수 있다. 대칭 행렬 $`[[0,1],[1,2]]`에서는 $`\mathrm{badDrop}(x)`와 $`T(x)`의 값이 같다. $`[[0,1],[2,3]]`에서는 $`T(x)=[[0,2],[1,3]]`이므로 원소가 다르고, $`A`에서는 모양부터 다르다. 연습 [C05-SYMMETRY](chapter-05/index.html#C05-SYMMETRY)가 이런 입력을 찾게 한다.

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

이제 최적화기는 증명된 성질 두 개를 가진 함수다. 6장은 컴파일러의 목적지로 넘어간다. $`x+⟨B⟩`의 뿌리에서 $`x`와 $`B`를 더하려면, 명령을 한 번에 하나씩 읽는 기계는 $`B`를 읽는 동안 $`x`의 값을 어딘가에 두어야 한다. 6장은 그 값을 스택에 둔다.

# 더 나아가기
%%%
tag := "ch05-going-further"
%%%

본문은 정리 5.5에서 끝난다. 이 절은 두 정리가 비용에 대해 주장하지 않는 것을 밝히고, 고쳐 쓰는 순서가 달라도 다시 만나는지 묻고, 고쳐 쓰기가 멈춘다는 것을 증명한다.

## 정리가 비용에 대해 말하지 않는 것
%%%
tag := "optimizer-cost"
%%%

$`≈`는 최종 결과만 비교한다. 계산이 덧셈을 몇 번 하는지, 도중에 어떤 행렬을 만드는지는 말하지 않으므로, 이 장은 $`\mathrm{opt}(e)`가 더 빨리 실행된다는 것을 증명하지 않는다. 그런 주장에는 비용 모형이 필요하다. 정규형이 최소라는 뜻도 아니다. $`T(x)+T(y)`에는 전치가 둘 있지만 쌍은 없으므로 $`\mathrm{opt}`는 그대로 돌려준다. $`T(x+y)`로 고쳐 쓰면 전치 하나를 아끼지만, §4.6.1은 두 식이 동치가 아님을 보였다.

```lean
example : opt distLeft = distLeft := rfl
```

## 다른 순서, 같은 결과
%%%
tag := "confluence"
%%%

$`T(T(x))+T(T(y))`에는 첫 걸음이 둘 있고, 두 걸음은 서로 다른 식을 낸다(§4.2, §4.5). 두 길 모두 두 걸음 만에 $`x+y`에 닿는다. 한 식에서 출발한 어떤 두 길도 언제나 공통의 식까지 이어 갈 수 있는 재작성 체계를 *합류적*이라 한다. 쌍 규칙은 합류적이고, $`\mathrm{opt}`는 그중 한 길을 고른다. 일반적인 체계에서 합류성은 증명이 필요하고, 그 방법은 이 책의 범위를 넘는다.

## 고쳐 쓰기는 멈춘다
%%%
tag := "termination"
%%%

고쳐 쓰는 걸음마다 전치가 둘 사라지므로, 어떤 식에서도 걸음이 끝없이 이어질 수 없다. 이를 진술하기 위해 식의 노드 수를 센다.

```lean (name := size)
def size : Expr → Nat
  | .lit _ | .var _ => 1
  | .trans e => size e + 1
  | .add l r => size l + size r + 1

example : size bigE = 5 := rfl
example : size (opt bigE) = 3 := rfl
```

한 걸음으로 $`u⟶v`이면 $`\mathrm{size}(v)<\mathrm{size}(u)`이다. Pair는 크기가 $`\mathrm{size}(d)+2`인 $`T(T(d))`를 $`d`로 바꾼다. 나머지 세 규칙은 양쪽에 같은 수의 노드를 더하므로 전제의 부등식이 그대로 이어진다. 그러므로 $`e`에서 출발하는 걸음의 열은 걸음이 많아야 $`\mathrm{size}(e)`개다. 크기는 자연수이고 걸음마다 줄기 때문이다. Pair는 실제로 노드를 둘 지우지만, 상계에는 줄어든다는 사실만 필요하다. 나머지 세 규칙이 이어 가는 것도 이 엄격한 부등식이다. 이런 척도가 *종료성*을 증명한다. 과제 [C05-TERMINATE](chapter-05/index.html#C05-TERMINATE)는 이 증명을 Lean에서 `omega`로 완성한다.

# 요약
%%%
tag := "ch05-summary"
number := false
%%%

이 장의 번호 붙은 정의와 정리:

:::table +header
*
  * 번호
  * 진술
  * Lean 이름
*
  * 정의 5.1
  * 순회는 자식을 처리한 뒤 전치마다 국소 함수를 적용한다. 최적화기는 $`\mathrm{cancelPair}`를 쓴다.
  * `walk`, `cancelPair`, `opt`
*
  * 보조정리 5.2
  * (a) $`\mathrm{cancelPair}(c)≈T(c)`. (b) 환경 하나에서 국소 법칙이 모든 $`e`에 대해 $`\mathrm{walk}\ f\ e`의 결과를 준다.
  * `cancelPair_equiv`, `walk_value`
*
  * 정리 5.3
  * 모든 $`c`에 대해 $`f(c)≈T(c)`이면 $`\mathrm{walk}\ f\ e≈e`이다. 특히 $`\mathrm{opt}(e)≈e`이다.
  * `walk_equiv`, `opt_equiv`
*
  * 정의 5.4
  * 식의 어디에서도 전치가 전치 바로 위에 놓이지 않는다.
  * `notTrans`, `NoPair`
*
  * 정리 5.5
  * $`\mathrm{opt}`의 출력은 정규형이다.
  * `cancel_normal`, `opt_normal`
:::

이 장의 Lean 구성 요소, 절 순서대로. 마지막 칸은 이 장에서 새로 나왔는지, 앞 장의 것을 새로 응용했는지를 적는다.

:::table +header
*
  * 구성 요소
  * 하는 일
  * 구분
*
  * 인자로 받는 `(f : Expr → Expr)`
  * 정의가 함수를 매개변수로 받는다. `walk`는 어떤 국소 함수에도 쓸 수 있다.
  * 새로 나옴
*
  * `fail_if_success tac`
  * `tac`이 실패할 때만 성공한다. 적용되지 않는 전술을 기록한다.
  * 새로 나옴
*
  * 재귀로 정의한 `def … : Expr → Prop`
  * `True`, `False`, `∧`로 명제를 절마다 정의한다(`NoPair`, `notTrans`).
  * 본문에서는 새로 나옴. 먼저 쓴 곳은 과제 C02-NOERR
*
  * `True.intro`, `trivial`
  * `True`이거나 계산하면 `True`가 되는 목표를 증명한다.
  * 새로 나옴
*
  * 재귀 `Prop`에 쓰는 `⟨_, _⟩`, `h.1`, `h.2`
  * 정의가 계산해 내는 논리곱을 만들고 푼다.
  * 0장, §5.3에서 응용
*
  * 함수로 쓰는 `Expr.trans`
  * 함수가 올 자리에 생성자를 넘긴다(`walk Expr.trans`).
  * 새로 나옴
*
  * `simp only [size]` 뒤의 `omega`
  * 척도를 펼치고 남은 선형 부등식을 닫는다.
  * 0장, 과제 C05-TERMINATE(§5.5.3)에서 응용
:::

마지막 명령은 두 중심 정리가 기대는 공리를 나열한다. `propext`는 Lean 코어의 표준 공리이고, 증명에 `sorry`가 남으면 `sorryAx`가 더해진다.

```lean (name := axioms)
#print axioms opt_equiv
#print axioms opt_normal
```

```leanOutput axioms
'Chapter05.opt_equiv' depends on axioms: [propext]
```

```leanOutput axioms
'Chapter05.opt_normal' depends on axioms: [propext]
```

이 장의 연습 문제는 [연습](chapter-05/index.html#ch05-exercises)과 [과제](chapter-05/index.html#ch05-homework) 절에 있다.

::::proofExercise "칠판 종합 연습 — 왜 바깥만 보거나 위에서 아래로 훑는 패스는 전치 쌍을 놓치기 쉬운가"
`T(T(T(T(x))))`와 `T(⟨B⟩ + T(T(x)))` 위에서 §5.4의 `topOnce` 및 하향식 패스를 상향식 `walk`와 비교하고, `C05-LITERAL`의 `foldLiteral`과 결합할 때 왜 `walk`가 모듈식으로 안전한지 설명하라.

1. `T(T(T(T(x))))`와 `T(⟨B⟩ + T(T(x)))`에서 맨 바깥 쌍 하나만 벗기는 `topOnce`는 각각 `T(T(x))`와 `T(⟨B⟩ + T(T(x)))`를 남겨 둘 다 `NoPair` 정규형을 어긴다.
2. 또한 `walk`에 `foldLiteral`처럼 자식 변환 결과가 부모에서 보던 생성자를 바꿀 수 있는 국소 규칙을 넣을 때, 하향식 검사는 자식이 정규형에 도달하기 *전에* 부모를 지나쳐 버리지만, 상향식 `walk`는 언제나 이미 `NoPair c`를 만족하는 정규화된 자식 `c`를 `cancelPair`에 건네준다.
::::

# 더 읽을거리
%%%
tag := "ch05-further"
number := false
%%%

* Tobias Nipkow, Gerwin Klein, [_Concrete Semantics with Isabelle/HOL_](https://concrete-semantics.org/), Springer, 2014, §3.1.3 「Constant Folding」. 산술식의 최적화기를 재귀로 정의하고 그 보존을 구조적 귀납으로 증명한다.
* Anne Baanen, Alexander Bentkamp, Jasmin Blanchette, Xavier Généreux, Johannes Hölzl, Jannis Limperg, [_The Hitchhiker's Guide to Logical Verification_](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf), 2026 데스크톱판, §2.2 「Function Definitions」, §5.2 「Structural Induction」, §5.3 「Structural Recursion」. 고차 함수, 구조적 귀납이 만드는 목표, 구조적 재귀가 멈추는 이유를 다룬다.
* Franz Baader, Tobias Nipkow, _Term Rewriting and All That_, Cambridge University Press, 1998, 2장 「Abstract Reduction Systems」. 일반적인 재작성의 합류성과 종료성을 다룬다.

# 연습
%%%
tag := "ch05-exercises"
number := false
%%%

본문의 정의를 바로 써 보는 손계산·반례·짧은 Lean 증명이다. 풀기 전에 종이에 먼저 적어 보자. 시작 파일을 복사하고 검사기를 실행하는 방법은 [1장 연습](chapter-01/index.html#ch01-exercises) 머리의 안내와 같다.

## C05-APPLY · 손으로 적용하기 ★
%%%
tag := "C05-APPLY"
%%%

네 번 전치한 $`T(T(T(T(x))))`와 $`T(x)+T(⟨B⟩)`에 규칙과 $`\mathrm{opt}`를 손으로 적용한다. 먼저 종이에서 $`\mathrm{opt}`의 결과 식을 구하고, Lean이 같은 답을 내는지 확인한다. 시작 파일은 두 식을 `four`와 `mixed`로 정의한다.

1. `opt four`는 어떤 식인가? 두 쌍이 모두 사라졌는가? 답을 `ex1aAnswer`에 적고 `ex1a`를 증명한다.
1. `four`에서 $`x`까지 가는 규칙의 열을 쓴다. 규칙을 두 번 쓴다(`ex1b`).
1. `mixed`에는 지울 쌍이 없다. 이를 `NoPair`로 확인하고(`ex1c`) `opt mixed = mixed`를 보인다(`ex1d`).

```
cp -n exercises/05/C05-APPLY.lean MyC05Apply.lean
python3 check_exercise.py C05-APPLY MyC05Apply.lean
```

힌트: $`\mathrm{opt}`는 자식을 먼저 처리한다. §5.1처럼 맨 안쪽의 $`T(x)`부터 $`\mathrm{cancelPair}`를 한 겹에 한 번씩 적용해 표로 적어 보자.

[풀이 ↓](chapter-05/index.html#sol-C05-APPLY)

## C05-SYMMETRY · 대칭과 비대칭 ★
%%%
tag := "C05-SYMMETRY"
%%%

1. $`x`에 `badDrop`을 적용한 결과가 $`T(x)`와 같아 보이는 정사각행렬 `blindM`과, 원소에서 갈라지는 정사각행렬 `sharpM`을 고른다(`ex4a_blind`, `ex4a_sharp`).
1. §4.6.1의 셋째 진술을 다른 입력에서 재현한다. $`x`에 `xs`를, $`y`에 `ys`를 넣었을 때 $`T(x)+T(y)`와 $`T(x+y)`가 서로 다른 모양 쌍으로 실패하도록 `xs`, `ys`를 고른다(`ex4b`). 두 모양이 모두 정사각형이면 안 된다. 이유를 §4.6.1에서 찾아 적어 보자.

```
cp -n exercises/05/C05-SYMMETRY.lean MyC05Symmetry.lean
python3 check_exercise.py C05-SYMMETRY MyC05Symmetry.lean
```

힌트: 정사각행렬 $`m`은 모든 좌표에서 $`m[i,j]=m[j,i]`일 때 꼭 그때 $`τ(m)=m`이므로, `sharpM`에는 $`(0,1)`과 $`(1,0)`에 서로 다른 수를 넣자. `ex4b`는 §4.6.1의 표에서 두 식이 다른 오류를 내는 줄을 본다.

[풀이 ↓](chapter-05/index.html#sol-C05-SYMMETRY)

## C05-IDEMPOTENT · 고정점과 멱등성 ★★
%%%
tag := "C05-IDEMPOTENT"
%%%

§5.3 끝에서 진술한 사실을 증명하고, 정리 5.5와 합쳐 멱등성을 얻는다.

1. $`\mathrm{NoPair}(e)`이면 $`\mathrm{opt}(e)=e`이다(`opt_fixed`).
1. 이 사실과 정리 5.5로 $`\mathrm{opt}(\mathrm{opt}(e))=\mathrm{opt}(e)`를 얻는다(`opt_idem`).

```
cp -n exercises/05/C05-IDEMPOTENT.lean MyC05Idempotent.lean
python3 check_exercise.py C05-IDEMPOTENT MyC05Idempotent.lean
```

힌트: 전치 경우에서 `simp only [opt, walk] at *`로 `opt`를 펼치고 귀납가정을 쓰면 목표는 `cancelPair c = .trans c`가 된다. `h.1`이 $`c`가 전치로 시작하지 않는다고 말하므로 `cases c`로 나눈다.

[풀이 ↓](chapter-05/index.html#sol-C05-IDEMPOTENT)

## C05-REACH · `opt e`는 규칙으로 도달 ★★
%%%
tag := "C05-REACH"
%%%

`Steps`는 `Rewrites`를 0번 이상 쓴 것이다. 시작 파일은 보조정리 세 개 `steps_append`, `steps_congrT`, `steps_congrAdd`를 준다. 이를 써서 $`\mathrm{opt}(e)`가 $`e`에서 규칙을 유한 번 써서 얻어짐을 증명한다(`opt_steps`).

```
cp -n exercises/05/C05-REACH.lean MyC05Reach.lean
python3 check_exercise.py C05-REACH MyC05Reach.lean
```

힌트: 전치 경우에서 먼저 귀납가정을 전치 안으로 옮겨 $`T(c)⟶^{*}T(\mathrm{opt}(c))`를 얻는다. 그다음 `cases hc : opt c`로 $`\mathrm{cancelPair}`가 쌍을 지우는 경우와 $`T`를 다시 씌우는 경우를 나눈다.

[풀이 ↓](chapter-05/index.html#sol-C05-REACH)

# 과제
%%%
tag := "ch05-homework"
number := false
%%%

언어와 규칙을 넓히는 과제다. 시작 파일을 복사하고 검사하는 방법은 연습과 같다.

과제 [C05-SCALE](chapter-05/index.html#C05-SCALE)과 7장의 과제는 2장의 확장 언어 `SExpr` 위의 순회를 함께 쓴다. `SExpr`는 정수 배율 $`a`를 가진 스칼라곱 $`a·e`를 더한 언어이고, 아래 세 정의는 $`\mathrm{walk}`, $`\mathrm{cancelPair}`, $`\mathrm{opt}`에 스칼라곱 경우 하나를 더한 것이다. 그 경우는 자식만 처리하고 배율은 그대로 둔다.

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

## C05-LITERAL · 리터럴 접기 ★★
%%%
tag := "C05-LITERAL"
%%%

규칙에 $`T(⟨m⟩)⟶⟨τ(m)⟩`를 더한다. 새 판단 `Rewrites₂`는 `Rewrites`의 네 규칙에 `lit`을 더한 것이다.

1. 정리 4.5의 새 경우를 증명한다(`Rewrites₂.sound`의 `lit` 경우).
1. `walk_equiv`(정리 5.3)를 재사용해 리터럴까지 접는 순회 `walk foldLiteral`의 보존을 얻는다. 어느 자식에서 가정 `∀ c, f c ≈ T(c)`가 처음으로 새 증명을 요구하는지 `foldLiteral_equiv`의 경우 나눔에서 찾는다.
1. $`T(⟨B⟩)`에 $`\mathrm{opt}`는 아무것도 하지 않지만 `walk foldLiteral`은 계산한다. 결과를 `foldedB`에 적는다(`foldedB_spec`).

```
cp -n exercises/05/C05-LITERAL.lean MyC05Literal.lean
python3 check_exercise.py C05-LITERAL MyC05Literal.lean
```

힌트: `eval ρ (.trans (.lit m))`와 `eval ρ (.lit (transpose m))`를 각각 펼쳐 보자. 둘 다 같은 `Except.ok` 값이다.

[풀이 ↓](chapter-05/index.html#sol-C05-LITERAL)

## C05-SCALE · 스칼라곱 ★★
%%%
tag := "C05-SCALE"
%%%

스칼라곱 줄기를 이어 푸는 독자를 위한 과제다. 스칼라곱 언어 `SExpr`와 평가 `seval`은 2장이, 행렬 연산 `scaleMatrix`는 1장이 정의한다. 이 과제는 위의 공용 정의 `swalk`, `scancel`을 쓴다.

1. `swalk_value`의 새 경우를 증명한다.
1. `SNoPair`의 `scale` 절을 완성한다. $`T(a·e)`의 $`T`와 $`e` 사이에 `scale`이 끼어 있을 때 규칙 Pair가 적용되는지를 따져 보자. 절을 정하고 나면 `sopt_normal`의 새 경우와 `scale_not_normal`을 증명한다.
1. $`x`의 모양이 2×3인 환경에서 $`0·(x+⟨B⟩)`는 2×3 영행렬 `Z23`을 내므로 상수 `⟨Z23⟩`과 값이 같다($`A`와 $`B`로 손으로 확인한다). 그러나 $`x=D`에서는 같지 않다. 후자를 증명한다(`zero_const_not_equiv`).

```
cp -n exercises/05/C05-SCALE.lean MyC05Scale.lean
python3 check_exercise.py C05-SCALE MyC05Scale.lean
```

힌트: 3번은 환경 하나로 충분하다. 가정 `h`를 `ρD`에 적용한다. 왼쪽 식의 결과가 오류라는 등식은 `rfl`로 증명되고, 그 등식으로 고쳐 쓰면 오류와 `ok` 값이 같다는 가정이 남는다.

[풀이 ↓](chapter-05/index.html#sol-C05-SCALE)

## C05-TERMINATE · 걸음마다 식이 작아진다 ★★★
%%%
tag := "C05-TERMINATE"
%%%

§5.5.3은 고쳐 쓰기가 멈춘다는 것을 종이 위에서 논증했다. §5.5.3의 함수 `size`로 이를 Lean에서 증명한다.

1. 한 걸음은 식을 작게 만든다. `Rewrites u v`이면 `size v < size u`이다(`rewrites_size_lt`). 걸음에 대한 규칙 귀납을 쓴다.
1. 0번 이상의 걸음은 식을 크게 만들지 않는다. `Steps u v`이면 `size v ≤ size u`이다(`steps_size_le`).
1. 종이에서: 1번이 한 식에서 출발하는 끝없는 걸음의 열을 배제하는 이유는 무엇인가?

```
cp -n exercises/05/C05-TERMINATE.lean MyC05Terminate.lean
python3 check_exercise.py C05-TERMINATE MyC05Terminate.lean
```

힌트: `omega`는 `size`를 펼치지 않는다. 경우마다 먼저 `simp only [size]`를 써서 목표를 합 사이의 부등식으로 만든 뒤, `omega`가 귀납가정과 합쳐 닫게 한다.

[풀이 ↓](chapter-05/index.html#sol-C05-TERMINATE)

# 풀이
%%%
tag := "ch05-solutions"
number := false
%%%

## C05-APPLY · 손으로 적용하기
%%%
tag := "sol-C05-APPLY"
%%%

$`\mathrm{opt}`는 안쪽 겹부터 처리한다. $`\mathrm{cancelPair}(x)=T(x)`, 그 위에서 $`\mathrm{cancelPair}(T(x))=x`, 다시 $`T(x)`, 마지막에 $`x`다. 네 겹은 두 쌍이므로 둘 다 사라지고 $`x`가 남는다. 규칙의 열로는 뿌리에서 Pair를 두 번 쓴다. 첫 걸음은 $`d=T(T(x))`로 네 겹을 두 겹으로 줄이고, 둘째 걸음은 $`d=x`다.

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

## C05-SYMMETRY · 대칭과 비대칭
%%%
tag := "sol-C05-SYMMETRY"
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

## C05-IDEMPOTENT · 고정점과 멱등성
%%%
tag := "sol-C05-IDEMPOTENT"
%%%

`NoPair`인 식에서는 $`\mathrm{cancelPair}`가 전치를 되붙이기만 한다. 전치 가지는 자식이 전치가 아님(`h.1`)을 보여 $`T`를 그대로 두고, 덧셈 가지는 두 귀납가정을 쓴다. 그러므로 $`\mathrm{opt}(e)`는 정리 5.5로 `NoPair`이고, $`\mathrm{opt}`를 한 번 더 적용해도 변하지 않는다.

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

## C05-REACH · `opt e`는 규칙으로 도달
%%%
tag := "sol-C05-REACH"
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

## C05-LITERAL · 리터럴 접기
%%%
tag := "sol-C05-LITERAL"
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

## C05-SCALE · 스칼라곱
%%%
tag := "sol-C05-SCALE"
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

## C05-TERMINATE · 걸음마다 식이 작아진다
%%%
tag := "sol-C05-TERMINATE"
%%%

규칙 귀납은 경우 네 개를 낸다. Pair에서 목표는 펼친 뒤 $`\mathrm{size}(d)<\mathrm{size}(d)+1+1`이다. InT에서는 $`\mathrm{size}(v)+1<\mathrm{size}(u)+1`이고, InL과 InR에서는 다른 피연산자가 양쪽에 같은 수를 더한다. 이 세 경우에 `omega`에 필요한 것이 귀납가정 $`\mathrm{size}(v)<\mathrm{size}(u)`이다. `Steps`에서 경우 `refl`은 $`\mathrm{size}(e)≤\mathrm{size}(e)`이고, 경우 `step`은 첫 걸음에 대한 1번과 나머지에 대한 귀납가정을 합친다.

걸음의 열 $`e_0⟶e_1⟶e_2⟶⋯`는 $`\mathrm{size}(e_0)>\mathrm{size}(e_1)>\mathrm{size}(e_2)>⋯`를 준다. $`\mathrm{size}(e_0)`에서 시작해 엄격히 줄어드는 자연수의 열은 걸음이 많아야 $`\mathrm{size}(e_0)`개이므로, 모든 걸음의 열은 유한하다.

```lean -keep
theorem rewrites_size_lt {u v : Expr} (h : Rewrites u v) : size v < size u := by
  induction h with
  | pair d => simp only [size]; omega
  | inT _ ih => simp only [size]; omega
  | inL r _ ih => simp only [size]; omega
  | inR l _ ih => simp only [size]; omega

theorem steps_size_le {u v : Expr} (h : Steps u v) : size v ≤ size u := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step r _ ih => have := rewrites_size_lt r; omega
```

```lean -show
end Chapter05
```
