-- English SHA-256: c13a220412831826735d85266010d54e01be79c58a47a0d171c5c09929c56225
-- Terminology SHA-256: 57f839ddfa8051ad778b38b44d4184f6bbfc5460d496ce3a9bfd6ac5ff130c0e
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
*이 장에서.* 한 번의 순회로 최적화기 `opt`를 정의하고, 구조적 귀납으로 국소 법칙을 의미 보존으로 끌어올린 뒤, 그 출력에 이웃한 전치 쌍이 남지 않음을 증명한다.

*선수 지식.* 4장의 의미 동치, 보조정리 4.3, 보조정리 4.4(합동), 그리고 식에 대한 구조적 귀납.

*이어지는 내용.* 6장은 컴파일러의 목적지가 되는 스택 기계와 명령열을 도입한다.
:::

*Lean 4* · [ToyJaxBook.Core.Ch05](lean/Ch05.html) (최적화기) · [전체 Lean 소스](lean/index.html)

1·2장의 평가가 이상화된 인터프리터라면, 4장의 재작성 규칙은 이상화된 최적화기다. 인터프리터는 식 하나와 입력 하나를 받아 값이나 첫 오류를 돌려주고, 최적화기는 입력을 보기 전에 식의 모양을 고쳐 쓴다. 이 장을 덮을 때 독자는 어떤 변환에 대해 ‘의미가 보존되었는가’와 ‘이중 전치가 사라졌는가’를 서로 다른 증명으로 말할 수 있어야 한다. 구체적으로는 전치 쌍을 지우는 최적화기가 모든 환경에서 값과 첫 오류를 보존한다는 정리 5.2과, 그 출력에 이웃한 전치 쌍이 남지 않는다는 정리 5.4을 증명한다.

아무것도 고치지 않는 변환을 생각해 보자. 이 변환은 원래 식을 그대로 돌려주므로 4장의 모든 비교를 통과한다. 그래도 이중 전치를 지웠다고 할 수는 없다. 그렇다면 ‘지웠다’는 말은 어떤 조건으로 요구해야 할까? 이 장은 요구를 둘로 나눈다. 정리 5.2은 변환이 결과를 바꾸지 않는다고 말하고, 정리 5.4은 출력의 어느 자리에도 연속한 전치가 남아 있지 않다고 말한다. 항등 변환은 앞의 것만 만족한다.

```lean -show
namespace Chapter05

open Chapter01 (Matrix shape transpose transpose_twice sample column view toRows)
open Chapter01 (scaleMatrix)
open Chapter02 (Expr Env eval inputs observe Observation EvalError SExpr seval)
open Chapter04
```

# 한 번의 순회로 모두 지우기
%%%
tag := "opt-traversal"
%%%

규칙은 어느 쌍을 지울지 정하지 않는다. 컴파일러에 넣으려면 입력을 받아 식 하나를 돌려주는 함수가 필요하다. 가장 단순한 설계는 식을 아래에서 위로 한 번 훑으면서, 전치를 만나는 자리마다 이미 접은 자식을 보고 결정하는 것이다. 순회 자체는 함수 $`\mathrm{walk}\ f`가 맡고, 전치 한 겹을 어떻게 다룰지는 인자 $`f`가 정한다.

*정의 5.1 (순회와 최적화).* $`\mathrm{walk}\ f`는 리터럴과 변수를 그대로 두고, 덧셈에서는 두 자식을 각각 제자리에서 접으며, 전치 $`T(c)`에서는 자식 $`c`를 먼저 접은 뒤 그 결과에 $`f`를 적용한다. $`\mathrm{cancelPair}(c)`는 $`c=T(d)`이면 $`d`를, 그 밖에는 $`T(c)`를 돌려준다. 최적화기는 $`\mathrm{opt}=\mathrm{walk}\ \mathrm{cancelPair}`이다.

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

표의 네 줄은 Lean이 `rfl`로 확인한다. 두 쪽의 정의를 펼쳐 계산하면 같은 식이 되기 때문이다. 이 장은 이런 계산 예를 보편 정리 5.4로 올리는 데까지 간다.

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

$`\mathrm{opt}`는 규칙이 아니라 함수이지만 결과는 규칙과 맞는다. $`T(T(T(x)))`는 어느 위치를 지워도 $`T(x)`이고 함수가 낸 결과도 $`T(x)`이다. 다만 이 장이 증명하는 것은 ‘함수의 결과가 규칙의 결과와 같다’가 아니라 ‘함수가 의미를 바꾸지 않는다’이다. $`\mathrm{opt}(e)`가 $`e`에서 규칙을 유한 번 써서 얻어진다는 도달 가능성은 별개의 성질이며 과제 [C05-REACH](chapter-05/index.html#C05-REACH)가 다룬다. 정리 5.2이 증명할 성질은 $`P(e):\ \mathrm{walk}\ f\ e≈e`이고, 식의 구조에 대해 귀납한다. 먼저 귀납 원리를 분명히 해 두자. 식은 유한한 나무이므로 다음이 성립한다.

*식에 대한 구조적 귀납.* 성질 $`P`가 (i) 모든 리터럴 $`⟨m⟩`과 (ii) 모든 변수 $`x`에서 성립하고, (iii) $`P(c)`이면 $`P(T(c))`이고, (iv) $`P(l)`과 $`P(r)`이면 $`P(l+r)`이면, 모든 식 $`e`에 대해 $`P(e)`이다.

이유는 이렇다. $`P(e)`가 거짓인 식이 있다면 그중 가장 작은 식이 있다. 그 식이 잎이면 (i)이나 (ii)에 걸리고, 전치나 덧셈이면 자식이 더 작으므로 $`P`를 만족하여 (iii)이나 (iv)에 걸린다. 어느 쪽이든 모순이다. (iii)과 (iv)의 전제 $`P(c)`, $`P(l)`, $`P(r)`이 *귀납가정*이다. 식에 대한 이번 귀납에서 귀납가정이 나오는 곳은 이 둘뿐이다. §4.3과 §4.4의 규칙 귀납에서는 유도 나무가 귀납의 대상이고 규칙의 전제가 귀납가정이다. 여기서는 식 자체의 모양으로 경우를 나눈다.

$`\mathrm{walk}`에 넣을 $`f`에게 요구할 조건은 국소 법칙이다. $`\mathrm{walk}`가 $`f`를 적용하는 순간 자식은 이미 접힌 상태이므로 어떤 모양인지 알 수 없다. 그러므로 $`f`는 _모든_ 자식 $`c`에 대해 $`T(c)`를 올바르게 대신해야 한다. 이 조건을 먼저 $`\mathrm{cancelPair}`에서 확인한다. $`c=T(d)`이면 $`\mathrm{cancelPair}(c)=d`이고, 보조정리 4.3과 대칭성이 $`d≈T(T(d))=T(c)`를 준다. $`c`가 그 밖이면 $`\mathrm{cancelPair}(c)=T(c)`이므로 반사성이다.

*정리 5.2 (국소 규칙의 보존).* 함수 $`f:\mathrm{Expr}→\mathrm{Expr}`가 모든 자식 $`c`에 대해 $`f(c)≈T(c)`를 만족하면, 모든 식 $`e`에 대해 $`\mathrm{walk}\ f\ e≈e`이다. 특히 $`\mathrm{opt}(e)≈e`이다.

_증명._ $`e`에 대한 구조적 귀납으로 $`P(e):\ \mathrm{walk}\ f\ e≈e`를 증명한다.

_경우 잎 ($`e=⟨m⟩` 또는 $`e=x`)._ $`\mathrm{walk}`가 잎을 그대로 돌려주므로 $`\mathrm{walk}\ f\ e=e`이고 반사성이다.

_경우 $`e=T(c)`._ 귀납가정은 $`\mathrm{walk}\ f\ c≈c`이다. 정의에 따라 $`\mathrm{walk}\ f\ (T(c))=f(\mathrm{walk}\ f\ c)`이다. 이 식을 두 걸음으로 $`T(c)`에 잇는다. 첫 걸음은 국소 법칙이다. 자식 자리에 $`\mathrm{walk}\ f\ c`를 넣으면 $`f(\mathrm{walk}\ f\ c)≈T(\mathrm{walk}\ f\ c)`이다. 둘째 걸음은 귀납가정을 전치 안으로 옮기는 것이다(보조정리 4.4 ⓐ). $`T(\mathrm{walk}\ f\ c)≈T(c)`이다. 두 걸음을 추이성으로 이으면 다음 사슬이 된다.

$$`\begin{gathered}\mathrm{walk}\ f\ (T(c))\;=\;f(\mathrm{walk}\ f\ c)\;≈\;T(\mathrm{walk}\ f\ c)\;≈\;T(c)\end{gathered}`

둘째 걸음은 정리 4.5의 InT 경우와 같은 합동 논증이다.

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

둘째는 정의 4.1이 `∀ ρ`를 포함한다는 점이다. `walk_value`처럼 환경을 고정해 증명한 정리를 그대로 `opt e ≈ e`에 쓰면, 목표가 `∀ ρ, …` 형태이므로 Lean이 “Type mismatch”를 보고한다. 오류의 둘째 줄이 `eval ?m.3 (walk cancelPair e) = eval ?m.3 e`처럼 환경을 모르는 상태로 나온다. 해결은 `fun ρ => …`로 환경을 하나 소개한 뒤 쓰는 것이다. 다음 조각의 `walk_equiv`가 이 포장이다. 국소 법칙 가정도 `∀ c, f c ≈ .trans c`로 읽히며 `law c ρ`가 `walk_value`가 요구하는 등식과 정의상 같다. `eval ρ (.trans c)`는 `(eval ρ c).map transpose`와 같기 때문이다. `cancelPair_equiv`는 앞에서 한 확인이다. `cancelPair`의 둘째 절이 전치가 아닌 모든 자식을 받으므로 `cases c`로 네 생성자를 나눠야 각 경우의 `cancelPair c`가 계산된다.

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
Lean 4 형식화 · `Chapter05.opt_equiv`

동반 모듈 `ToyJaxBook.Core.Ch05`은 최적화기의 의미 보존을 `opt_equiv`로 증명한다. [전체 증명 보기](lean/Ch05.html#opt_equiv).
:::

이상이 마디 하나의 국소 법칙을 순회로 나무 전체에 올리고 다시 최적화기로 올리는 구조다. 같은 구조는 7장에서 다시 쓰인다. 최적화한 식을 번역해 실행해도 원래 식의 결과가 유지된다는 정리가 `opt_equiv`를 쓴다.

# 정말 없어졌는가
%%%
tag := "no-pair"
%%%

정리 5.2은 $`\mathrm{opt}`가 결과를 바꾸지 않는다고 말하지만 이중 전치가 사라졌다고는 말하지 않는다. 아무것도 하지 않는 변환도 같은 결론을 만족하기 때문이다. $`\mathrm{unchanged}(e)=e`는 모든 $`ρ`에서 결과가 같으니 정리 5.2의 결론을 만족한다. 식을 다시 조립하기만 하는 $`\mathrm{walk}\ T`도 있다. 이 순회는 전치마다 $`T`를 되붙이므로 국소 법칙 $`T(c)≈T(c)`를 만족하고, 정리 5.2이 $`\mathrm{walk}\ T\ e≈e`를 보장한다. 두 변환 모두 입력을 그대로 돌려준다. 정리 5.2만으로는 $`\mathrm{opt}`와 이들을 가를 수 없다. 이중 전치가 사라졌다는 주장은 보존과 다른 성질이므로 다른 정의와 다른 증명이 필요하다.

필요한 성질은 “출력의 어느 자리에도 전치 바로 아래에 전치가 없다”이다. 이 말은 식의 _모든_ 부분 트리에 대한 조건이다. 뿌리만 보면 $`⟨B⟩+T(T(x))`는 덧셈이어서 조건을 통과하지만, 오른쪽 자식 안에 쌍이 있다. 그래서 정의는 식의 구조를 따라 재귀한다.

*정의 5.3 (NoPair).* $`\mathrm{NoPair}(e)`는 다음 재귀로 정의한 명제다. 리터럴과 변수에서는 참이다. $`l+r`에서는 $`\mathrm{NoPair}(l)∧\mathrm{NoPair}(r)`이다. $`T(c)`에서는 $`c`가 전치로 시작하지 않고 $`\mathrm{NoPair}(c)`이다.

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

*정리 5.4 (출력 나무의 구조).* 모든 식 $`e`에 대해 $`\mathrm{NoPair}(\mathrm{opt}(e))`이다.

_증명._ 먼저 보조 사실을 하나 보인다. $`\mathrm{NoPair}(c)`이면 $`\mathrm{NoPair}(\mathrm{cancelPair}(c))`이다. $`c=T(d)`이면 $`\mathrm{cancelPair}(c)=d`이고, $`\mathrm{NoPair}(T(d))`의 둘째 성분이 $`\mathrm{NoPair}(d)`이다. $`c`가 전치가 아니면 $`\mathrm{cancelPair}(c)=T(c)`이다. 이때 $`c`는 전치로 시작하지 않고 가정이 $`\mathrm{NoPair}(c)`를 주므로 $`\mathrm{NoPair}(T(c))`이다.

이제 $`e`에 대한 구조적 귀납이다. _경우 잎._ 참이다. _경우 $`e=T(c)`._ $`\mathrm{opt}(T(c))=\mathrm{cancelPair}(\mathrm{opt}(c))`이다. 귀납가정이 $`\mathrm{NoPair}(\mathrm{opt}(c))`를 주고, 보조 사실이 $`\mathrm{cancelPair}`를 씌워도 $`\mathrm{NoPair}`임을 준다. _경우 $`e=l+r`._ 두 귀납가정을 짝지으면 $`\mathrm{NoPair}(\mathrm{opt}(l)+\mathrm{opt}(r))`이다. □

이 증명에서 가장 많은 일을 하는 것은 보조 사실의 첫째 경우다. 접힌 자식 $`c'=\mathrm{opt}(c)`가 $`T(d)`이면 $`T(c')=T(T(d))`가 쌍이 되므로 $`\mathrm{cancelPair}`가 그 쌍을 지워 $`d`를 남긴다. 귀납가정이 $`c'`가 이미 $`\mathrm{NoPair}`라고 말하므로 $`d` 안에도 쌍이 없다. 나머지 경우에는 $`T(c')`를 붙여도 새 쌍이 생기지 않는다. 이 증명이 쓰는 것은 $`\mathrm{cancelPair}`의 두 경우뿐이어서, 이 보조 사실만으로는 의미 보존이 따라 나오지 않는다. 의미 보존은 정리 5.2이 따로 증명한다.

구체적인 식으로 확인하자. $`\mathrm{opt}(⟨B⟩+T(T(T(x))))`는 덧셈의 두 자식을 각각 접어 $`⟨B⟩+T(x)`이다. 오른쪽 자식이 $`T(x)`가 됨은 위 표에서 보았다. $`\mathrm{NoPair}(⟨B⟩+T(x))`는 정의에 따라 $`\mathrm{NoPair}(⟨B⟩)`와 $`\mathrm{NoPair}(T(x))`의 논리곱이다. 앞은 리터럴이어서 참이다. 뒤는 ‘$`x`가 전치로 시작하지 않는다’(변수이므로 참)와 $`\mathrm{NoPair}(x)`(참)의 논리곱이다. 반면 원래 식 $`⟨B⟩+T(T(T(x)))`는 오른쪽 자식에서 $`\mathrm{NoPair}(T(T(T(x))))`의 첫 성분 ‘$`T(T(x))`가 전치로 시작하지 않는다’가 거짓이어서 $`\mathrm{NoPair}`가 아니다. 정리 5.4은 이런 확인을 모든 식에 대해 한 번에 해 준다.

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
  * 정리 5.2(의미 보존)
  * 정리 5.4(NoPair)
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

첫째 줄의 변환은 의미를 지켰으나 구조가 없다. $`e=T(T(x))`에서 $`\mathrm{unchanged}(e)=e`이고, $`\mathrm{NoPair}(e)`의 첫 성분인 $`\mathrm{notTrans}(T(x))`가 거짓이다. 둘째 줄의 $`\mathrm{walk}\ \mathrm{badDrop}`은 구조를 갖추었으나 의미를 잃었다. 이 변환은 전치를 모두 지우므로 출력에 전치가 하나도 없고, 모든 식에서 $`\mathrm{NoPair}(\mathrm{walk}\ \mathrm{badDrop}\ e)`가 성립한다. 국소 함수로 보아도 $`\mathrm{NoPair}(c)`이면 $`\mathrm{NoPair}(\mathrm{badDrop}(c))`가 자명하다. 그 대신 정리 5.2의 _가정_을 어긴다. $`c=x`, $`ρ=ρ_A`이면 $`\mathrm{badDrop}(x)`의 값은 $`A`로 2×3이고 $`T(x)`의 값은 $`τ(A)`로 3×2이다. 모양이 다르므로 $`\mathrm{badDrop}(c)≈T(c)`가 모든 $`c`에서 성립하지는 않는다. 가정을 어긴 함수로는 결론도 깨진다. $`e=T(x)`에서 $`\mathrm{walk}\ \mathrm{badDrop}\ e=x`는 $`T(x)`와 같지 않다. 두 결함은 서로 다른 정리를 어기므로 서로 다른 증명이 필요하다.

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

`badDrop_normal`은 정리 5.4과 같은 모양의 귀납이지만, 전치 가지에서 `badDrop`이 인자를 그대로 돌려주므로 귀납가정이 곧 결론이다. `unchanged_not_normal`의 증명 `fun h => h.1`은 가정 `h : NoPair (T (T x))`의 첫 성분이 `notTrans (T x)`, 곧 `False`라는 사실을 그대로 쓴다. `badDrop_breaks_law`의 `not_equiv_of_observe`는 §4.1의 도구다.

한 가지 더 알아 둘 점이 있다. 전치 하나를 지우는 결함은 입력을 잘못 고르면 들키지 않는다. 대칭 정사각행렬 $`[[0,1],[1,2]]`에서는 $`\mathrm{badDrop}(x)`와 $`T(x)`가 같은 행렬이다. 비대칭 정사각행렬 $`[[0,1],[2,3]]`에서는 $`T(x)=[[0,2],[1,3]]`이어서 원소가 갈라진다. 2×3인 $`A`에서는 모양이 이미 갈린다. 반례를 찾는 일은 결함이 어느 성질에서 드러나는지를 아는 일이다. 구체적인 세 입력으로 이를 직접 시험해 보는 것이 연습 [C05-SYMMETRY](chapter-05/index.html#C05-SYMMETRY)다.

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

마지막으로 실용 보조정리 하나를 진술해 둔다. $`\mathrm{NoPair}(e)`이면 $`\mathrm{opt}(e)=e`이다. 이미 쌍이 없는 식은 $`\mathrm{opt}`가 건드리지 않는다는 뜻이다. 증명은 정리 5.4과 같은 구조적 귀납이며, 이 장은 증명을 쓰지 않고 과제 [C05-IDEMPOTENT](chapter-05/index.html#C05-IDEMPOTENT)로 보낸다. 이 보조정리와 정리 5.4을 합치면 $`\mathrm{opt}`의 멱등성이 나온다. $`\mathrm{opt}(e)`가 $`\mathrm{NoPair}`이므로 $`\mathrm{opt}(\mathrm{opt}(e))=\mathrm{opt}(e)`이다.

# 한계와 다음 장
%%%
tag := "optimizer-limits"
%%%

$`≈`는 최종 결과만 본다. 계산이 몇 번의 덧셈을 했는지, 중간에 어떤 행렬이 만들어졌는지, 값이 메모리의 어디에 놓였는지는 말하지 않는다. 그래서 이 장의 결론은 “$`\mathrm{opt}(e)`가 더 빠르다”가 아니다. 이중 전치를 제거하면 대개 계산이 줄어든다고 기대할 수 있지만, 그 주장을 증명하려면 별도의 비용 모형이 필요하다. 정리 5.4의 $`\mathrm{NoPair}`도 인접한 쌍이 없다는 것까지만 보장하고 전치의 최소 개수는 말하지 않는다. 예컨대 $`T(x)+T(y)`는 전치가 둘이지만 이 장의 규칙에서 멈춘다. 멈추는 직접 이유는 인접한 쌍이 없다는 것이다. 실제로 $`\mathrm{opt}(T(x)+T(y))`는 입력과 같다. 전치 하나로 줄인 $`T(x+y)`는 별개의 문제다. §4.6.1의 셋째 진술이 두 식이 동치가 아님을 보이므로, 분배 규칙은 쌍 제거 규칙처럼 건전한 규칙으로 더할 수 없다.

```lean
example : opt distLeft = distLeft := rfl
```

이 장이 다루지 않는 것도 분명히 해 둔다. 첫째는 일반 재작성 체계의 합류성과 종료성이다. 한 걸음 뒤의 결과는 이미 $`T(T(x))+T(T(y))`에서 두 가지로 갈린다. 이 식에서는 두 길이 모두 두 걸음 뒤에 $`x+y`에 이르지만, 이는 이 규칙 하나에서 우연히 맞는 사실이다. 갈라진 길이 늘 다시 만난다는 합류성은 일반적으로 증명이 필요한 성질이고, 그 방법은 Baader와 Nipkow의 _Term Rewriting and All That_이 다룬다. 이 규칙의 종료성은 쉽다. Pair가 노드를 두 개 줄이므로 규칙을 쓸 수 있는 횟수가 식의 크기를 넘지 못한다. 그러나 일반 정리의 증명은 이 과정의 범위를 넘는다. 둘째는 문맥의 일반화다. 이 장의 문맥 $`C`는 구멍이 하나뿐이다. 구멍이 둘인 문맥이나 환경까지 바꾸는 문맥은 이 책이 필요로 하지 않는다.

마지막으로 다음 장과 이어 보자. 접은 식 $`x+⟨B⟩`를 한 번에 한 칸씩 읽는 기계가 실행한다고 상상해 보자. 뿌리의 덧셈을 하려면 $`x`의 값과 $`B`가 동시에 필요하다. 그런데 기계는 명령을 한 줄씩만 읽으므로 $`x`를 먼저 읽은 뒤 $`B`를 읽는 동안 $`x`의 값을 어딘가에 보관해야 한다. 그 보관 장소를 기계의 스택으로 정하고 스택 위에서 명령이 값을 읽고 쓰는 규칙을 세우는 것이 6장이다. 이 장이 남긴 정리 5.2은 7장에서 최적화한 식의 코드를 실행해도 소스의 값과 첫 오류가 유지된다는 정리 7.3의 증명에서 한 단계를 맡는다.

# 이 장에서 새로 소개한 Lean 구성 요소
%%%
tag := "constructs-optimizer"
%%%

이름과 한 줄 설명만 적는다. 앞 장들에서 쓴 구성 요소는 다시 설명하지 않는다.

:::table +header
*
  * 종류
  * 이름
  * 한 줄 설명
*
  * 선언
  * `Prop` 값 재귀 정의
  * 패턴 매칭으로 명제를 정의한다(`NoPair`, `notTrans`). `True`, `False`, `∧`를 쓴다.
:::

앞 장의 도구를 넓혀 쓰는 곳도 있다. 3장의 `∧` 증거와 투영은 이 장에서 `Prop` 값 재귀 정의의 증거로 쓰인다(`⟨True.intro, h⟩`, `h.1`, `h.2`).

마지막 명령으로 이 장의 두 중심 정리가 어떤 공리에 기대는지 확인한다. 아래 두 줄은 정리 5.2의 따름과 정리 5.4에 해당한다.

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

출력은 `opt_equiv`와 `opt_normal`이 Lean 코어의 표준 공리 `propext`에만 기댄다고 보고한다(명제 외연성에서 온다). 증명에 `sorry`가 남아 있으면 이 목록에 `sorryAx`가 나타난다.

이 장의 연습 문제는 [연습](chapter-05/index.html#ch05-exercises)과 [과제](chapter-05/index.html#ch05-homework) 절에 있다.

# 연습
%%%
tag := "ch05-exercises"
number := false
%%%

본문의 정의를 바로 써 보는 손계산·반례·짧은 Lean 증명이다. 풀기 전에 종이에 먼저 적어 보자. 시작 파일을 복사하고 검사기를 실행하는 방법은 [1장 연습](chapter-01/index.html#ch01-exercises) 머리의 안내와 같다.

## C05-APPLY · 손으로 적용하기
%%%
tag := "C05-APPLY"
%%%

네 번 전치한 $`T(T(T(T(x))))`와 $`T(x)+T(⟨B⟩)`에 규칙과 $`\mathrm{opt}`를 손으로 적용한다. 먼저 종이에서 $`\mathrm{opt}`의 결과 식을 구하고, Lean이 같은 답을 내는지 확인하라. 시작 파일은 두 식을 `four`와 `mixed`로 정의한다.

1. `opt four`는 어떤 식인가? 두 쌍이 모두 사라졌는가? 답을 `ex1aAnswer`에 적고 `ex1a`를 증명한다.
1. `four`에서 $`x`까지 가는 규칙의 열을 쓴다. 규칙을 두 번 쓴다(`ex1b`).
1. `mixed`에는 지울 쌍이 없다. 그것을 `NoPair`로 확인하고(`ex1c`) `opt mixed = mixed`를 보인다(`ex1d`).

```
cp -n exercises/05/C05-APPLY.lean MyC05Apply.lean
python3 check_exercise.py C05-APPLY MyC05Apply.lean
```

[풀이](chapter-05/index.html#sol-C05-APPLY)

:::disclosure
힌트 · 안쪽부터 접기

$`\mathrm{opt}`는 자식을 먼저 접는다. 맨 안쪽의 $`T(x)`부터 $`\mathrm{cancelPair}`를 한 번씩 적용해 표로 적어 보자.
:::

## C05-SYMMETRY · 대칭과 비대칭
%%%
tag := "C05-SYMMETRY"
%%%

1. 전치를 전부 지우는 `badDrop`을 $`x`에 적용한 결과가 $`T(x)`와 같아 보이는 정사각행렬 `blindM`과, 원소에서 갈라지는 정사각행렬 `sharpM`을 고른다(`ex4a_blind`, `ex4a_sharp`).
1. §4.6.1의 셋째 진술을 다른 입력에서 재현한다. $`x`에 `xs`를, $`y`에 `ys`를 넣었을 때 $`T(x)+T(y)`와 $`T(x+y)`가 서로 다른 모양 쌍으로 실패하도록 `xs`, `ys`를 고른다(`ex4b`). 두 모양이 모두 정사각형이면 안 된다. 이유를 본문 §4.6.1에서 찾아 적어 보자.

```
cp -n exercises/05/C05-SYMMETRY.lean MyC05Symmetry.lean
python3 check_exercise.py C05-SYMMETRY MyC05Symmetry.lean
```

[풀이](chapter-05/index.html#sol-C05-SYMMETRY)

:::disclosure
힌트 1 · 대각선에 대해 대칭

정사각행렬 $`m`에서 $`τ(m)=m`이려면 모든 좌표에서 $`m[i,j]=m[j,i]`여야 한다. `sharpM`에는 $`(0,1)`과 $`(1,0)`에 서로 다른 수를 넣자.
:::

:::disclosure
힌트 2 · 다른 오류가 나는 줄

§4.6.1의 표에서 두 식이 다른 오류를 내는 줄을 보라. 그 줄의 두 입력은 어떤 모양인가?
:::

# 과제
%%%
tag := "ch05-homework"
number := false
%%%

언어와 규칙을 넓히는 과제다. 시작 파일을 복사하고 검사하는 방법은 연습과 같다.

과제 [C05-SCALE](chapter-05/index.html#C05-SCALE)과 7장의 과제는 2장의 확장 언어 `SExpr` 위의 순회를 함께 쓴다. `SExpr`는 정수 배율 $`a`를 가진 스칼라곱 $`a·e`를 더한 언어이고, 아래 세 정의는 $`\mathrm{walk}`, $`\mathrm{cancelPair}`, $`\mathrm{opt}`에 스칼라곱 가지 하나를 더한 것이다. 스칼라곱 가지는 자식만 접고 배율은 그대로 둔다.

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

## C05-LITERAL · 리터럴 접기
%%%
tag := "C05-LITERAL"
%%%

규칙에 $`T(⟨m⟩)⟶⟨τ(m)⟩`를 더한다. 새 판단 `Rewrites₂`는 `Rewrites`의 네 규칙에 `lit`을 더한 것이다.

1. 정리 4.5의 새 가지를 증명한다(`Rewrites₂.sound`의 `lit` 가지).
1. 본문의 `walk_equiv`를 재사용해 리터럴까지 접는 순회 `walk foldLiteral`의 보존을 얻는다. 어느 자식에서 `walk_equiv`의 가정 `∀ c, f c ≈ T(c)`가 처음으로 새 증명을 요구하는지 `foldLiteral_equiv`의 경우 나눔에서 찾아라.
1. $`T(⟨B⟩)`에 $`\mathrm{opt}`는 아무것도 하지 않지만 `walk foldLiteral`은 계산한다. 결과를 `foldedB`에 적어라(`foldedB_spec`).

```
cp -n exercises/05/C05-LITERAL.lean MyC05Literal.lean
python3 check_exercise.py C05-LITERAL MyC05Literal.lean
```

[풀이](chapter-05/index.html#sol-C05-LITERAL)

:::disclosure
힌트 · 리터럴 하나의 전치

`eval ρ (.trans (.lit m))`와 `eval ρ (.lit (transpose m))`를 각각 펼쳐 보자. 둘 다 같은 `Except.ok` 값이다.
:::

## C05-IDEMPOTENT · 고정점과 멱등성
%%%
tag := "C05-IDEMPOTENT"
%%%

§5.2 끝에서 진술한 실용 보조정리를 증명하고, 정리 5.4과 합쳐 멱등성을 얻는다.

1. $`\mathrm{NoPair}(e)`이면 $`\mathrm{opt}(e)=e`이다(`opt_fixed`).
1. 이 사실과 정리 5.4로 $`\mathrm{opt}(\mathrm{opt}(e))=\mathrm{opt}(e)`를 얻는다(`opt_idem`).

```
cp -n exercises/05/C05-IDEMPOTENT.lean MyC05Idempotent.lean
python3 check_exercise.py C05-IDEMPOTENT MyC05Idempotent.lean
```

[풀이](chapter-05/index.html#sol-C05-IDEMPOTENT)

:::disclosure
힌트 · 전치 가지

`simp only [opt, walk] at *`로 `opt`를 펼치고 귀납가정을 쓰면 목표는 `cancelPair c = .trans c`가 된다. `h.1`이 $`c`가 전치로 시작하지 않는다고 말하므로 `cases c`로 나눈다.
:::

## C05-REACH · `opt e`는 규칙으로 도달
%%%
tag := "C05-REACH"
%%%

`Steps`는 `Rewrites`를 0번 이상 쓴 것이다. 시작 파일은 보조정리 세 개 `steps_append`, `steps_congrT`, `steps_congrAdd`를 준다. 이를 써서 $`\mathrm{opt}(e)`가 $`e`에서 규칙 유한 번으로 얻어짐을 증명한다(`opt_steps`). 심화 과제다.

```
cp -n exercises/05/C05-REACH.lean MyC05Reach.lean
python3 check_exercise.py C05-REACH MyC05Reach.lean
```

[풀이](chapter-05/index.html#sol-C05-REACH)

:::disclosure
힌트 · 전치 가지를 두 단계로

먼저 귀납가정을 전치 안으로 옮겨 $`T(c)⟶^{*}T(\mathrm{opt}(c))`를 얻는다. 그다음 `cases hc : opt c`로 $`\mathrm{cancelPair}`가 쌍을 지우는 경우와 $`T`를 되붙이는 경우를 나눈다.
:::

## C05-SCALE · 스칼라곱
%%%
tag := "C05-SCALE"
%%%

이어 푸는 독자를 위한 과제다. 스칼라곱 언어 `SExpr`와 평가 `seval`은 2장이, 행렬 연산 `scaleMatrix`는 1장이 정의한다. 이 과제는 위의 공용 정의 `swalk`, `scancel`을 쓴다.

1. `swalk_value`의 새 가지를 증명한다.
1. `SNoPair`의 `scale` 절을 완성한다. $`T(a·e)`의 $`T`와 $`e` 사이에 `scale`이 끼어 있을 때 규칙 Pair가 적용되는지를 따져 보자. 절을 정하고 나면 `sopt_normal`의 새 가지와 `scale_not_normal`을 증명한다.
1. $`x`의 모양이 2×3인 환경에서 $`0·(x+⟨B⟩)`는 2×3 영행렬 `Z23`을 내므로 상수 `⟨Z23⟩`과 값이 같다($`A`와 $`B`로 손으로 확인하라). 그러나 $`x=D`에서는 같지 않다. 후자를 증명한다(`zero_const_not_equiv`).

```
cp -n exercises/05/C05-SCALE.lean MyC05Scale.lean
python3 check_exercise.py C05-SCALE MyC05Scale.lean
```

[풀이](chapter-05/index.html#sol-C05-SCALE)

:::disclosure
힌트 · 환경 하나로 충분하다

가정 `h`를 `ρD`에 적용한다. 왼쪽 식의 결과가 오류라는 등식은 `rfl`로 증명되고, 그 등식으로 바꿔 쓰면 오류와 `ok`가 같다는 가정이 남는다.
:::

# 풀이
%%%
tag := "ch05-solutions"
number := false
%%%

## C05-APPLY · 손으로 적용하기
%%%
tag := "sol-C05-APPLY"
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

## C05-IDEMPOTENT · 고정점과 멱등성
%%%
tag := "sol-C05-IDEMPOTENT"
%%%

`NoPair`인 식에서는 $`\mathrm{cancelPair}`가 전치를 되붙이기만 한다. 전치 가지는 자식이 전치가 아님(`h.1`)을 보여 $`T`를 그대로 두고, 덧셈 가지는 두 귀납가정을 쓴다. 그러므로 $`\mathrm{opt}(e)`는 정리 5.4로 `NoPair`이고, $`\mathrm{opt}`를 한 번 더 적용해도 변하지 않는다.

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

```lean -show
end Chapter05
```
