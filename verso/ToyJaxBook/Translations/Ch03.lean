-- English SHA-256: d30d33c1ba77821dc1945ad930bd1216a4cc87674560829bb59824853017ada6
-- Terminology SHA-256: 5494b032a9362817fcf8d2d07983fab75379249fc80bff5883853e5fb0ccdb65
import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Translations.Ch02

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "큰걸음 의미론과 규칙 귀납" =>
%%%
tag := "ch03"
file := "chapter-03"
%%%

:::chapterGuide
*이 장에서.* 2장의 평가를 추론 규칙 여덟 개로 적고, 규칙과 평가기가 같은 결과를 냄을 증명하고, 규칙의 결론에서 전제를 거꾸로 읽어 낸다.

*선수 지식.* 2장.

*이어지는 내용.* 4장은 두 식의 뜻이 같다는 것을 정의하고, 전치 쌍을 지워도 값과 첫 오류가 모두 그대로임을 증명한다.
:::

*Lean 4* · [이 장의 Lean 파일](lean/Ch03.html) · [전체 Lean 소스](lean/index.html) · 모듈 `Chapter03` · 실습·과제 5문항 (`C03-TRACE`–`C03-DET`)

:::keyTerms
용어 :: 기호 / Lean :: 뜻 :: 첫 등장
판단 :: $`ρ ⊢ e ⇓ R` :: 환경 $`ρ`에서 식 $`e`가 결과 $`R`로 평가됨을 나타내는 귀납 술어 `Evaluates ρ e R` :: §3.1, §3.3
유도 :: `Evaluates` 증명 항 :: 뿌리에 결론 판단을 두고 하위 나무로 전제를 증명한 유한한 평가 규칙 나무 :: §3.2
규칙 귀납 :: `induction h with` :: 유도 `h : Evaluates ρ e R`의 8개 생성자별로 목표를 나누는 귀납 :: §3.4
역전 :: `cases h with` :: 유도 `h`의 결론 판단 형태로부터 마지막에 쓰일 수 있었던 규칙과 전제를 거꾸로 읽는 추론 :: §3.6
:::

프로그래밍 언어의 정의는 흔히 구문마다 추론 규칙 하나로 뜻을 정한다. 부분의 결과에서 전체의 결과를 얻는 규칙이다. 인터프리터는 같은 결과를 재귀로 계산한다. 컴파일러에 관한 증명은 둘 중 어느 쪽에서 출발해도 되지만, 두 서술이 일치한다는 사실을 먼저 보여야 한다.

*평가 규칙은 평가기와 같은 결과를 내는가?*

2장의 평가기 `eval`은 이상화된 인터프리터다. 이 장은 같은 인터프리터를 규칙 여덟 개로 서술한다. 각 규칙은 식의 결과를 자식의 결과로 정당화한다. 규칙을 Lean의 귀납 술어로 옮기고, 규칙과 `eval`이 두 방향으로 일치함을 증명하고, 역전으로 결론에서 전제를 읽어 낸다.

:::figureDiagram "ch03-eval-vs-derivation"
Toy JAX 의미론의 두 동치 표현: 재귀 평가기 `eval`과 큰걸음 귀납 술어 `Evaluates` (`ρ ⊢ e ⇓ R`).
:::

:::table +header
*
  * 비교 기준
  * 재귀 평가기 (`eval`)
  * 큰걸음 귀납 술어 (`Evaluates`, $`ρ ⊢ e ⇓ R`)
*
  * Lean 표현
  * 함수 `Env → Expr → Result`
  * 8개 생성자를 가진 귀납 술어 `Env → Expr → Result → Prop`
*
  * 직접 실행 여부
  * `#eval`과 `rfl`로 결과를 즉시 계산 가능
  * 명제(`Prop`) 영역에 살며 증명 항으로 유도 나무를 조립·분해
*
  * 결정성과 전체성
  * Lean 함수는 값을 하나만 돌려주므로 자동으로 성립
  * 별도 정리로 증명해야 함(따름정리 3.4). 잘못된 규칙은 겹치거나 빈틈이 생김
*
  * 핵심 증명 강점
  * 등식 재작성(`rw [eval_add]`)과 식 나무 `e`에 대한 구조적 귀납
  * 규칙 귀납(`induction h`가 성공·오류 갈래를 미리 분리)과 `cases h` 역전
:::

```lean -show
namespace Chapter03

open Chapter01 (Matrix shape transpose transpose_twice sample column view)
open Chapter01 (scaleMatrix transpose_scale)
open Chapter02
```

# 평가 규칙 여덟 개
%%%
tag := "evaluation-rules"
%%%

*판단* $`ρ⊢e⇓R`은 “환경 $`ρ`에서 식 $`e`를 평가하면 결과 $`R`을 얻는다”라고 읽는다. 결과는 정의 2.2처럼 성공이나 오류다. 판단 하나는 식과 그 최종 결과를 잇는다. 그 사이에 필요한 계산은 규칙의 전제로 나타난다.

규칙의 가로줄 위에는 먼저 세워야 할 판단이나 확인할 조건을, 아래에는 그 전제로 얻는 판단을 적는다. 위가 비어 있으면 다른 평가 판단 없이 바로 결론을 쓸 수 있다. 같은 글자가 한 규칙 안에 여러 번 나오면 같은 대상을 가리킨다. 특히 전제의 환경 $`ρ`가 결론에도 그대로 나타난다.

*정의 3.1 (첫 오류의 평가).* $`ρ⊢e⇓R`은 다음 여덟 규칙을 유한 번 사용해 결론으로 얻을 수 있다는 뜻이다. $`τ`는 정의 1.1의 행렬 전치다. 덧셈 규칙에서 두 값 $`a,b`가 같은 모양이면 $`\mathrm{sum}(a,b)`는 정의 2.1의 좌표별 합이다. $`\mathrm{shape}(a)`는 $`a`의 행과 열 수를 그 순서로 적은 모양이다.

$$`\dfrac{}{ρ⊢⟨m⟩⇓\mathrm{ok}(m)}\;\textsf{Lit}\qquad \dfrac{}{ρ⊢x⇓\mathrm{ok}(ρ(x))}\;\textsf{Var}`

_Lit_은 리터럴 안의 행렬을 꺼낸다. _Var_는 이름을 환경에서 읽는다. 환경이 모든 이름의 값을 주기 때문에 두 규칙에는 오류 경우가 없다. 이름마다 모양이 정해져 있지는 않다. 두 환경에서 _Var_의 결론은 같은 $`x`에 대해 다른 행렬을 돌려줄 수 있다.

$$`\dfrac{ρ⊢e⇓\mathrm{ok}(m)}{ρ⊢T(e)⇓\mathrm{ok}(τ(m))}\;\textsf{T-ok}\qquad \dfrac{ρ⊢e⇓\mathrm{error}(d)}{ρ⊢T(e)⇓\mathrm{error}(d)}\;\textsf{T-err}`

_T-ok_의 가로줄 위에 있는 $`m`은 자식 식의 결과다. 그 자식이 리터럴이든 큰 덧셈이든 행렬을 얻었다는 전제 하나를 세우면 전치할 수 있다. _T-err_에서는 같은 $`d`가 위아래에 등장한다. $`d`는 앞서 수행한 모양 검사의 기록이다. 전치가 오류에 새 모양을 써 넣는 규칙은 없다.

$$`\dfrac{ρ⊢l⇓\mathrm{error}(d)}{ρ⊢l+r⇓\mathrm{error}(d)}\;\textsf{L-err}\qquad \dfrac{ρ⊢l⇓\mathrm{ok}(a)\quad ρ⊢r⇓\mathrm{error}(d)}{ρ⊢l+r⇓\mathrm{error}(d)}\;\textsf{R-err}`

_L-err_로 끝내려면 왼쪽의 실패 유도 하나면 된다. 오른쪽 식 $`r`은 가로줄 아래에 남아 있지만 위에 그 식을 다루는 전제가 없다. _R-err_로 끝내려면 왼쪽 성공의 유도와 오른쪽 실패의 유도가 모두 필요하다. 왼쪽의 값 $`a`는 결론에 등장하지 않는다. 이 값은 평가를 이미 끝냈어야 할 오류가 왼쪽에 없다는 전제를 채울 뿐이다.

$$`\dfrac{ρ⊢l⇓\mathrm{ok}(a)\quad ρ⊢r⇓\mathrm{ok}(b)\quad \mathrm{shape}(a)=\mathrm{shape}(b)}{ρ⊢l+r⇓\mathrm{ok}(\mathrm{sum}(a,b))}\;\textsf{A-ok}\qquad \dfrac{ρ⊢l⇓\mathrm{ok}(a)\quad ρ⊢r⇓\mathrm{ok}(b)\quad p=\mathrm{shape}(a), q=\mathrm{shape}(b)\quad p≠q}{ρ⊢l+r⇓\mathrm{error}(\mathrm{mismatch}(p,q))}\;\textsf{A-dim}`

_A-ok_과 _A-dim_에는 행렬을 얻은 판단 두 개와 모양 조건 하나가 있다. 모양이 같다는 것은 두 축이 각각 같다는 뜻이다. 둘 다 같으면 _A-ok_의 좌표별 합에 모든 좌표가 들어맞는다. 하나라도 다르면 _A-dim_가 새 오류를 만든다. 쌍의 첫째 모양은 늘 $`a`에서, 둘째 모양은 늘 $`b`에서 온다.

주어진 식의 결론을 찾을 때는 먼저 바깥 마디를 본다. $`T(e)`라면 후보는 전치 규칙 두 개이고, 자식의 판단이 둘 중 하나를 고른다. $`l+r`라면 왼쪽 자식의 판단부터 세운다. 그 결과가 오류면 후보는 _L-err_ 하나다. 성공이면 오른쪽 자식의 판단도 세운다. 둘 다 성공할 때에만 모양을 비교해 _A-ok_나 _A-dim_를 고른다.

가로줄 위에 두 전제를 적은 순서 자체가 평가 순서를 정하지는 않는다. 종이에서 오른쪽 전제를 먼저 읽어도 같은 규칙이다. 왼쪽 우선은 전제에 들어 있다. 오른쪽 오류 규칙은 _왼쪽 성공_을 요구하고, 왼쪽 오류 규칙에는 _오른쪽 전제_가 없다. 성공 전제를 빼면 무엇이 잘못되는지는 §3.7.1이 보이고, 지금 규칙에서는 식마다 결과가 꼭 하나임을 §3.6이 증명한다.

# 같은 식의 두 유도
%%%
tag := "two-derivations"
%%%

*유도*는 규칙을 적용해 쌓은 유한한 나무다. 뿌리는 그 유도가 증명하는 판단이고, 규칙의 각 전제는 그 위에 있는 더 작은 유도의 뿌리다. 2장의 예제 식 $`E=T(T(x+⟨B⟩))`의 유도를 환경마다 하나씩 적는다.

$`ρ_A`에서 먼저 $`x`를 읽어 $`A`를 얻고 리터럴에서 $`B`를 얻는다. 두 모양 $`2×3`이 같으므로 _A-ok_의 결론을 쓸 수 있다. 이 결론을 첫 전치의 전제로, 첫 전치의 결론을 둘째 전치의 전제로 다시 쓴다. 두 전치의 합성에서 정리 1.5의 행렬 법칙을 써서 $`τ(τ(S))`를 $`S`로 읽는다.

$$`\dfrac{\dfrac{\dfrac{\dfrac{}{ρ_A⊢x⇓\mathrm{ok}(A)}\;\textsf{Var}\quad \dfrac{}{ρ_A⊢⟨B⟩⇓\mathrm{ok}(B)}\;\textsf{Lit}\quad 2×3=2×3}{ρ_A⊢x+⟨B⟩⇓\mathrm{ok}(S)}\;\textsf{A-ok}}{ρ_A⊢T(x+⟨B⟩)⇓\mathrm{ok}(τ(S))}\;\textsf{T-ok}}{ρ_A⊢E⇓\mathrm{ok}(τ(τ(S)))}\;\textsf{T-ok}`

이 나무의 맨 아래 판단은 무엇을 계산했는지 한 줄로 알려 준다. 맨 위의 두 잎은 원소가 어디서 왔는지 기억한다. 가령 $`S`의 둘째 행 첫째 열에 왜 $`2`가 왔느냐고 물으면 _A-ok_까지 올라가 $`A`의 $`1`과 $`B`의 $`1`을 찾는다. 전치 두 번이 그 좌표를 되돌린다는 사실은 나무의 마지막 두 규칙에 해당한다.

$`ρ_D`에서도 변수와 리터럴은 모두 성공한다. 이번에는 $`D`의 $`3×1`과 $`B`의 $`2×3`이 다르다. _A-dim_에서 처음 생긴 오류를 $`d=\mathrm{mismatch}(3×1,2×3)`이라 쓰자. 그 위를 둘러싼 전치마다 _T-err_를 붙인다.

$$`\dfrac{\dfrac{\dfrac{\dfrac{}{ρ_D⊢x⇓\mathrm{ok}(D)}\;\textsf{Var}\quad \dfrac{}{ρ_D⊢⟨B⟩⇓\mathrm{ok}(B)}\;\textsf{Lit}\quad 3×1≠2×3}{ρ_D⊢x+⟨B⟩⇓\mathrm{error}(d)}\;\textsf{A-dim}}{ρ_D⊢T(x+⟨B⟩)⇓\mathrm{error}(d)}\;\textsf{T-err}}{ρ_D⊢E⇓\mathrm{error}(d)}\;\textsf{T-err}`

마지막 두 규칙을 지나도 $`d`에는 안쪽 덧셈의 두 모양이 그대로 들어 있다. $`T(D)`의 모양 $`1×3`이나 $`T(B)`의 모양 $`3×2`는 나타나지 않는다. 전치는 덧셈의 자식마다 붙은 것이 아니라 덧셈의 결과를 기다리기 때문이다. 실패 유도에 바깥 전치가 둘 있어도 모양 검사는 덧셈 자리 한 곳에서만 일어난다.

오류가 같은 두 결론도 필요한 전제는 다를 수 있다. $`E`를 바깥 덧셈의 왼쪽에 놓으면 $`ρ_D`에서 위의 유도가 _L-err_의 전제가 되고, 오른쪽 피연산자에 관한 것은 필요 없다. $`E`를 오른쪽에 놓으면 _R-err_는 왼쪽 피연산자가 성공한다는 유도도 요구한다. 연습 [C03-RULE](chapter-03/index.html#C03-RULE)에서 두 나무를 모두 적는다.

# Lean의 귀납 술어
%%%
tag := "evaluates-predicate"
%%%

정의 3.1의 _A-ok_는 모양의 등식 하나를 썼지만, Lean에서 그 전제는 행 수의 등식과 열 수의 등식 두 개로 나뉜다. _A-dim_의 `¬ (… ∧ …)`는 그 두 등식을 함께 얻을 수 없다는 뜻이다. 행과 열이 _둘 다_ 달라야 한다고 읽으면, §2.1에서 본 한 축만 다른 입력에서 틀린 규칙이 된다.

정의 3.1을 `Evaluates`로 옮긴다. `Evaluates ρ e R`의 타입은 `Prop`이다. 계산한 값을 담는 데이터 타입과 같은 `inductive`를 쓰지만, 이번에 생성자가 만드는 것은 평가 판단의 증거다. 예를 들어 `transError`는 자식이 `.error d`를 낸 유도를 받아, 전치 식도 같은 오류를 낸다는 판단의 유도를 만든다. 이처럼 가능한 유도를 생성자로 정해 둔 술어를 *귀납 술어*라 한다.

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

정의 3.1의 규칙 하나가 생성자 하나다. 생성자에서 화살표 앞의 타입은 규칙의 전제이고, 마지막 화살표 뒤의 타입은 결론이다. _Lit_과 _Var_는 `lit`과 `var`가, _T-ok_와 _T-err_는 `transOk`와 `transError`가, _L-err_와 _R-err_는 `addLeftError`와 `addRightError`가 되었다. 두 자식이 성공했을 때 _A-ok_는 `addOk`, _A-dim_는 `addMismatch`다.

전제는 인자에 드러난다. `addLeftError`에는 오른쪽 식 `r`을 적을 자리는 있지만 그 식의 유도를 넘길 자리는 없다. 생성자는 결론을 적는 데에만 `r`이 필요하다. `addRightError`에는 왼쪽이 `.ok a`가 되었다는 증거를 놓을 자리가 하나 더 있다. 중괄호 안의 인자는 대개 Lean이 전제나 목표에서 찾는다. 그래서 오류 `d`가 이미 목표에 적혀 있으면 생성자에 다시 줄 필요가 없다.

함수는 행렬 원소를 넣어 실행할 수 있고, 귀납 술어는 마지막에 쓴 규칙과 전제의 유도를 가리킬 수 있다. 예를 들어 함수에 $`E`와 $`ρ_D`를 주면 같은 모양 오류를 얻지만, 그 결과만으로는 어느 규칙에서 오류가 처음 생겼는지 알 수 없다. 유도에서는 오류를 만든 _A-dim_와 그 오류를 두 번 전달한 _T-err_가 각각 한 마디다. 반대로 함수가 있으면 유도 나무를 손으로 그리지 않고도 큰 입력을 검산할 수 있다.

이제 §3.2의 두 유도를 §2.4의 입력 `ρA`, `ρD`와 식 `bigE`로 Lean에 적는다. 성공 유도의 안쪽 합은 `addOk`로 세운다. 이 생성자에는 변수의 유도, 리터럴의 유도, 두 축의 등식이 필요하다. `rfl` 두 개는 이 입력에서 각 축이 양쪽에서 같은 자연수로 계산된다는 증거다. 그다음 두 번 전치해 얻은 유도의 결과를 정리 1.5로 `.ok S`로 고친다.

```lean
theorem sum_ok : Evaluates ρA sumExpr (.ok S) :=
  .addOk (.var "x") (.lit B) rfl rfl

theorem example_ok : Evaluates ρA bigE (.ok S) := by
  have h := Evaluates.transOk (Evaluates.transOk sum_ok)
  rw [transpose_twice] at h
  exact h
```

`rw [transpose_twice] at h`는 현재 목표 대신 가정 `h`의 타입을 고친다. 정리의 왼쪽에 맞는 `transpose (transpose S)`를 오른쪽 `S`로 바꾼다. `exact h`는 그렇게 얻은 유도의 타입이 목표와 같음을 확인하고 증명을 끝낸다.

실패 유도의 가운데에는 `addMismatch`를 놓는다. 행 수가 이미 $`3`과 $`2`로 다르므로, 행과 열이 모두 같다는 가정은 첫 등식에서 무너진다. `fun h => …`가 그 가정을 받고, `cases h.1`은 이 자연수 등식을 만들 수 있는 생성자가 없음을 확인한다. 그 위에 `transError` 두 개를 붙여도 결과의 오류는 바뀌지 않는다.

```lean
theorem sum_error : Evaluates ρD sumExpr (.error dDB) :=
  .addMismatch (.var "x") (.lit B) (fun h => by cases h.1)

theorem example_error : Evaluates ρD bigE (.error dDB) :=
  .transError (.transError sum_error)
```

특정한 두 입력에서는 유도와 계산이 같은 답을 냈다. 다음 두 절은 모든 식에서 둘이 일치함을 증명한다.

# 유도에서 계산으로
%%%
tag := "derivation-to-eval"
%%%

누군가 전치가 오류 속의 모양도 뒤집는다고 주장한다고 하자. 그 주장을 규칙으로 더하면 $`ρ_D`의 $`E`에 `eval`이 결코 내지 않는 결론이 생긴다. 반대로 열이 다를 때의 오류 규칙을 빠뜨리면, `eval`이 실패하는 식 가운데 유도가 아예 없는 식이 생긴다. 그래서 일치에는 두 방향이 있고, 각각 따로 증명한다. 이 절은 규칙에서 계산으로 간다.

:::annotatedFormula
$`\dfrac{\rho \vdash l \Downarrow \mathrm{ok}(a) \qquad \rho \vdash r \Downarrow \mathrm{error}(d)}{\rho \vdash l + r \Downarrow \mathrm{error}(d)}\;\textsf{R-err}`

*왼쪽 성공 전제 (`ρ ⊢ l ⇓ ok(a)`)*: 행렬 `a`는 가로줄 아래 결론에 나타나지 않지만, 증인 `a`를 요구함으로써 왼쪽 피연산자가 오류로 먼저 멈추지 않았음을 보증하여 순서 없는 전제들 속에 왼쪽 우선 순서를 새겨 넣는다.

*오른쪽 실패 전제 (`ρ ⊢ r ⇓ error(d)`)*: `l + r` 전체로 전달될 정확한 `EvalError` 오류를 공급하며, 오른쪽 식 `r`에 대한 전제가 아예 없는 `L-err` 규칙과 짝을 이룬다.
:::

*증명 전략.* `Evaluates`와 `eval`의 양방향 일치는 주어진 입력 데이터가 다르므로 서로 짝을 이루는 두 가지 귀납을 나누어 쓴다. 정리 3.2(`Evaluates.toEval`, $`\Rightarrow`)에서는 유도 `h : Evaluates ρ e R`가 전제로 주어져 있으므로 *규칙 귀납*(`induction h with`)을 택한다. 8개 갈래마다 자식들의 성공·오류 여부가 이미 결정되어 있어 `eval ρ e`를 `R`로 바꾸고 보조정리 2.3을 적용하면 바로 닫힌다. 반대로 정리 3.3(`eval_has_derivation`, $`\Leftarrow`)에서는 유도를 새로 지어야 하므로 식 나무 `e`에 대한 *구조적 귀납*(`induction e with`)을 택하고, 자식 계산 결과 `eval ρ c`를 `cases h : eval ρ c`로 패턴 매칭해 알맞은 규칙 생성자를 고른다.

*정리 3.2 (규칙에서 계산으로).* 모든 환경 $`ρ`, 식 $`e`, 결과 $`R`에 대해 $`ρ⊢e⇓R`이면 $`\mathrm{eval}_ρ(e)=R`이다.

유도가 주어졌으므로 유도에 귀납해 증명한다. *규칙 귀납*은 모든 유도에 관한 명제를 규칙마다 경우 하나씩 두어 증명한다. 각 규칙의 경우에서 전제의 유도들에 대해서는 명제를 가정하고(귀납가정), 결론에 대해 명제를 보인다. 유도는 모두 유한한 나무이므로 이 경우들이 모든 유도를 덮는다. §2.5의 구조적 귀납은 식의 나무를 따라갔다. 규칙 귀납은 유도의 나무를 따라가고, 각 경우가 이미 어느 자식이 성공하고 어느 자식이 실패했는지 알려 준다.

_증명._ _경우 Lit과 Var._ 전제도 귀납가정도 없다. 정의 2.4의 처음 두 등식이 $`\mathrm{ok}(m)`과 $`\mathrm{ok}(ρ(x))`를 준다.

_경우 T-ok와 T-err._ 귀납가정은 $`\mathrm{eval}_ρ(e)=\mathrm{ok}(m)`이거나 $`\mathrm{eval}_ρ(e)=\mathrm{error}(d)`이다. 앞의 것이면 전치 등식이 $`\mathrm{ok}(τ(m))`을 준다. 뒤의 것이면 계산은 전치하지 않고 $`d`에서 멈추고, 이것이 결론 $`\mathrm{error}(d)`이다.

_경우 L-err._ 귀납가정은 $`\mathrm{eval}_ρ(l)=\mathrm{error}(d)` 하나다. 덧셈 등식의 경우 (1)이 $`\mathrm{error}(d)`를 준다. 오른쪽은 평가하지 않으므로 그에 관한 귀납가정은 필요 없다.

_경우 R-err._ 귀납가정은 $`\mathrm{eval}_ρ(l)=\mathrm{ok}(a)`와 $`\mathrm{eval}_ρ(r)=\mathrm{error}(d)`이고, 경우 (2)가 $`\mathrm{error}(d)`를 준다.

_경우 A-ok와 A-dim._ 두 귀납가정이 행렬 둘을 주고, 경우 (3)에 $`\mathrm{add}(a,b)`가 남는다. _A-ok_에서는 규칙의 두 축 등식과 보조정리 2.3 (a)가 $`\mathrm{ok}(\mathrm{sum}(a,b))`를 준다. _A-dim_에서는 두 축 등식이 함께 성립하지 않는다는 전제와 보조정리 2.3 (b)가 $`a`와 $`b`의 모양을 그 순서로 담은 오류를 준다. □

Lean에서 유도 `h`에 `induction h with`를 쓰면 생성자 여덟 개마다 목표가 하나씩 생긴다. 전제의 유도마다 귀납가정이 하나씩 주어지는데, 이 귀납가정이 곧 그 전제의 계산 등식이다. `addLeftError` 경우에는 귀납가정이 `ih` 하나이고, `addRightError`부터는 `ihL`과 `ihR` 두 개다.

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

`rw`는 뿌리의 등식을 펼치고 자식의 계산을 귀납가정으로 바꾼다. 오른쪽까지 가는 경우에는 `simp only [Except.bind, ihR]`가 왼쪽의 성공을 넘기고 오른쪽 계산도 바꾼다. 마지막 두 경우에는 모양 검사만 남고, 보조정리 2.3의 `addMatrices_ok`와 `addMatrices_mismatch`가 그 검사를 닫는다. 아래 표는 `addRightError` 경우의 목표를 따라간다. Lean은 이름 `l`, `r`, `a`, `d`에 단검표를 붙이는데, 표는 이를 빼고 `Except.ok`와 `Except.error`를 줄여 적었다.

:::table +header
*
  * 단계
  * 목표
*
  * 시작
  * `⊢ eval ρ (l.add r) = .error d`
*
  * `eval_add`
  * `⊢ ((eval ρ l).bind fun a => (eval ρ r).bind fun b => addMatrices a b) = .error d`
*
  * `ihL`
  * `⊢ ((.ok a).bind fun a => (eval ρ r).bind fun b => addMatrices a b) = .error d`
*
  * `simp only [Except.bind, ihR]`
  * 남은 목표가 없다.
:::

`ihL`로 바꾸는 단계가 “왼쪽이 성공한다”는 전제다. 이어서 `Except.bind`가 오른쪽 계산으로 넘어가고, $`a`는 마지막 `addMatrices`에 쓰도록 남겨 둔다. `ihR`가 그 계산을 `.error d`로 바꾸고, 안쪽 `bind`가 오류를 그대로 넘긴다. 양변이 모두 `.error d`가 된다. 값 `a`는 목표에서 사라진다. _R-err_의 결론에 `a`가 나오지 않는 것과 같다. 4장은 같은 종류의 귀납으로 재작성 규칙이 의미를 지킴을 증명한다.

# 계산에서 유도로
%%%
tag := "eval-to-derivation"
%%%

반대 방향에서는 주어진 유도가 없으므로 유도를 만든다. 먼저 모든 식에 그 식의 계산 결과를 내는 유도가 있음을 보인다. 그다음 등식 $`\mathrm{eval}_ρ(e)=R`이 그 유도를 $`R`의 유도로 바꾼다.

*정리 3.3 (계산에서 규칙으로).* 모든 환경 $`ρ`와 식 $`e`에 대해 $`ρ⊢e⇓\mathrm{eval}_ρ(e)`이다. 따라서 $`ρ⊢e⇓R`은 $`\mathrm{eval}_ρ(e)=R`과 동치다.

_증명._ §2.5처럼 $`e`에 구조적 귀납을 한다. 잎에서는 _Lit_과 _Var_가 $`\mathrm{ok}(m)`과 $`\mathrm{ok}(ρ(x))`를 유도한다. $`T(e)`에서는 $`e`의 계산 결과로 경우를 나눈다. 귀납가정이 그 결과를 유도하고, _T-ok_나 _T-err_가 그 유도를 $`T(e)`의 결과까지 늘린다.

$`l+r`에서는 정의 2.4의 세 경우를 따른다. $`l`이 실패하면 그 유도에 _L-err_를 붙이고, 오른쪽 귀납가정은 쓰지 않는다. $`l`이 $`\mathrm{ok}(a)`를 내고 $`r`이 실패하면 두 유도로 _R-err_를 쓴다. 둘 다 성공하면 모양을 비교해, 두 축이 같으면 _A-ok_를, 아니면 _A-dim_를 쓴다. 둘째 주장에서 한 방향은 정리 3.2다. 다른 방향은 첫째 주장의 결론을 등식으로 바꿔 쓰면 된다. □

Lean에서 `cases h : eval ρ e with`는 결과가 성공인지 오류인지로 나눈다. 갈래마다 계산과 그 결과 사이의 등식 `h`를 남긴다. `rw [h] at ih`는 이 등식으로 귀납가정 `ih`의 타입을 고쳐, 자식의 유도가 그 갈래의 결과를 갖게 한다. 덧셈 경우에서 `by_cases`는 두 축 등식이 모두 성립하는지 묻는다. 논리곱의 증거에서 `.1`은 행 등식, `.2`는 열 등식이다. 그 부정의 증거는 그대로 `addMismatch`의 전제가 된다.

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

두 방향을 `↔` 하나로 묶는다. 익명 생성자 `⟨…, …⟩`는 왼쪽에서 오른쪽으로 가는 증명을 먼저, 오른쪽에서 왼쪽으로 가는 증명을 다음에 받는다. 뒤의 증명에서 `h ▸ eval_has_derivation ρ e`는 등식 `h : eval ρ e = R`로 유도 타입 속의 결과 `eval ρ e`를 바꾼다.

```lean
theorem evaluates_iff {ρ : Env} {e : Expr} {R : Result} :
    Evaluates ρ e R ↔ eval ρ e = R := by
  exact ⟨Evaluates.toEval, fun h => h ▸ eval_has_derivation ρ e⟩
```

# 결정성, 전체성, 역전
%%%
tag := "determinism-totality"
%%%

규칙 집합에 따라서는 한 식에 서로 다른 결과가 둘 생길 수도 있고(§3.7.1), 규칙이 빠져 결과가 하나도 없을 수도 있다. 지금 규칙에서는 둘 다 일어나지 않으며, 앞의 두 정리가 새 귀납 없이 이를 보여 준다.

*따름정리 3.4 (결정성과 전체성).* (a) $`ρ⊢e⇓R_1`이고 $`ρ⊢e⇓R_2`이면 $`R_1=R_2`이다. (b) 모든 $`ρ`와 $`e`에 대해 $`ρ⊢e⇓R`인 결과 $`R`이 있다.

_증명._ (a) 두 유도에 정리 3.2를 적용하면 $`R_1=\mathrm{eval}_ρ(e)=R_2`이다. (b) $`R=\mathrm{eval}_ρ(e)`로 잡으면 정리 3.3이 유도를 준다. □

결정성은 결과가 많아야 하나라는 뜻이고, 전체성은 적어도 하나라는 뜻이다. 두 성공은 모양과 모든 원소가 같고, 두 오류는 모양 쌍이 순서까지 같다. 전체성은 실패에도 해당한다. $`ρ_D`의 $`E`에서 유도를 가진 결과는 모양 오류다.

```lean
theorem evaluates_deterministic {ρ : Env} {e : Expr} {R₁ R₂ : Result}
    (h₁ : Evaluates ρ e R₁) (h₂ : Evaluates ρ e R₂) : R₁ = R₂ :=
  h₁.toEval.symm.trans h₂.toEval

theorem evaluates_total (ρ : Env) (e : Expr) : ∃ R, Evaluates ρ e R :=
  ⟨eval ρ e, eval_has_derivation ρ e⟩
```

`.symm`은 첫 등식을 뒤집고, `.trans`는 가운데 항이 같은 두 등식을 잇는다. 익명 생성자는 결과 `eval ρ e`와 그 결과의 유도로 `∃ R, …`의 증거를 만든다.

결과 전체가 아니라 유도를 끝낸 규칙의 전제만 필요할 때도 있다. $`ρ⊢T(e)⇓\mathrm{error}(d)`라고 하자. 마지막 규칙은 전치 규칙이고, _T-ok_의 결론은 성공이므로 _T-err_다. 그 전제는 $`ρ⊢e⇓\mathrm{error}(d)`이다. 이렇게 유도를 거꾸로 읽는 것을 *역전*이라 한다.

*보조정리 3.5 (전치 오류의 역전).* $`ρ⊢T(e)⇓\mathrm{error}(d)`이면 $`ρ⊢e⇓\mathrm{error}(d)`이다.

```lean
theorem trans_error_inv {ρ : Env} {e : Expr} {d : Chapter02.EvalError}
    (h : Evaluates ρ (.trans e) (.error d)) : Evaluates ρ e (.error d) := by
  cases h with
  | transError hChild => exact hChild
```

`cases h with`는 유도 `h`의 마지막 생성자로 경우를 나눈다. Lean은 `.trans e`와 `.error d` 꼴의 결론을 낼 수 없는 생성자를 빼므로 `transError`만 남고, 그 전제가 답이다. $`ρ_D`의 $`E`에 이 보조정리를 두 번 쓰면 안쪽 덧셈의 오류 유도에 닿는다. 규칙 귀납은 모든 전제에 명제를 쓰고, 역전은 마지막 규칙 하나만 풀어 본다. 과제 [C03-DET](chapter-03/index.html#C03-DET)은 둘을 함께 쓴다.

# 더 나아가기
%%%
tag := "ch03-going-further"
%%%

이 장의 본 줄기는 끝났다. 이 절은 다른 규칙 집합 두 가지를 살핀다. 하나는 평가 순서를 잊은 규칙이고, 다른 하나는 오른쪽을 먼저 평가하는 규칙이다.

## 순서를 잊은 규칙
%%%
tag := "forgetful-rules"
%%%

_R-err_는 왼쪽의 성공을 요구한다. `EvaluatesLoose`는 이 전제를 한 곳에서만 뺀다. `Evaluates`의 유도는 모두 그대로 받아들이고 규칙 하나를 더한다. 덧셈은 왼쪽 자식이 무엇을 하든 오른쪽 자식의 느슨한 오류로 실패할 수 있다. 다른 규칙은 새 판단 위에 다시 세우지 않는다. 예를 들어 _T-err_는 여전히 자식의 엄격한 유도를 요구하므로, 새 오류는 그 덧셈에서 멈춘다.

```lean
inductive EvaluatesLoose (ρ : Env) : Expr → Result → Prop where
  | strict {e : Expr} {R : Result} : Evaluates ρ e R → EvaluatesLoose ρ e R
  | addRightError (l : Expr) {r : Expr} {d : EvalError} :
      EvaluatesLoose ρ r (.error d) → EvaluatesLoose ρ (.add l r) (.error d)

theorem loose_left :
    EvaluatesLoose ρA competing (.error (.shapeMismatch (2, 3) (3, 1))) :=
  .strict (.addLeftError rightSum
    (.addMismatch (.var "x") (.var "y") (fun h => by cases h.1)))

theorem loose_right :
    EvaluatesLoose ρA competing (.error (.shapeMismatch (3, 2) (3, 1))) :=
  .addRightError leftSum
    (.strict (.addMismatch (.transOk (.var "x")) (.var "y") (fun h => by cases h.2)))
```

§2.2의 식 $`(x+y)+(T(x)+y)`인 `competing`을 $`ρ_A`에서 보자. 왼쪽 덧셈은 $`\mathrm{mismatch}(2×3,3×1)`로 실패하고, _L-err_가 그 오류를 넘긴다. 오른쪽 덧셈은 $`\mathrm{mismatch}(3×2,3×1)`로 실패하고, 새 규칙이 그 오류를 넘긴다. 이제 식의 결과가 둘이므로 이 느슨한 규칙은 결정적이지 않고, 어떤 평가기도 이 규칙과 일치할 수 없다. 따름정리 3.4 (a)를 참으로 만드는 것은 _R-err_의 왼쪽 전제다.

## 오른쪽 우선 규칙
%%%
tag := "right-first-rules"
%%%

§2.6의 오른쪽 우선 평가기 `evalRight`에는 따로 판단 $`ρ⊢e⇓'R`을 둔다. 그 규칙은 덧셈의 오류 전파 규칙 두 개만 바꾼다. 오른쪽 오류에는 왼쪽 전제가 필요 없고, 왼쪽 오류에는 오른쪽 성공이 필요하다.

$$`\dfrac{ρ⊢r⇓'\mathrm{error}(d)}{ρ⊢l+r⇓'\mathrm{error}(d)}\;\textsf{R-err}'\qquad \dfrac{ρ⊢r⇓'\mathrm{ok}(b)\quad ρ⊢l⇓'\mathrm{error}(d)}{ρ⊢l+r⇓'\mathrm{error}(d)}\;\textsf{L-err}'`

나머지 여섯 규칙은 정의 3.1에서 $`⇓`를 $`⇓'`로 바꾼 것이므로 _A-dim_는 여전히 왼쪽 모양을 먼저 적는다. Lean의 `EvaluatesRight`는 `Evaluates`의 생성자에서 두 전파 규칙만 바꾼 술어다.

```lean
inductive EvaluatesRight (ρ : Env) : Expr → Result → Prop where
  | lit (m : Matrix) : EvaluatesRight ρ (.lit m) (.ok m)
  | var (x : String) : EvaluatesRight ρ (.var x) (.ok (ρ x))
  | transOk {e : Expr} {m : Matrix} :
      EvaluatesRight ρ e (.ok m) → EvaluatesRight ρ (.trans e) (.ok (transpose m))
  | transError {e : Expr} {d : EvalError} :
      EvaluatesRight ρ e (.error d) → EvaluatesRight ρ (.trans e) (.error d)
  | addRightError (l : Expr) {r : Expr} {d : EvalError} :
      EvaluatesRight ρ r (.error d) → EvaluatesRight ρ (.add l r) (.error d)
  | addLeftError {l r : Expr} {b : Matrix} {d : EvalError} :
      EvaluatesRight ρ r (.ok b) → EvaluatesRight ρ l (.error d) →
      EvaluatesRight ρ (.add l r) (.error d)
  | addOk {l r : Expr} {a b : Matrix} :
      EvaluatesRight ρ l (.ok a) → EvaluatesRight ρ r (.ok b) →
      (hr : a.rows = b.rows) → (hc : a.cols = b.cols) →
      EvaluatesRight ρ (.add l r) (.ok (sumMatrix a b hr hc))
  | addMismatch {l r : Expr} {a b : Matrix} :
      EvaluatesRight ρ l (.ok a) → EvaluatesRight ρ r (.ok b) →
      ¬ (a.rows = b.rows ∧ a.cols = b.cols) →
      EvaluatesRight ρ (.add l r) (.error (.shapeMismatch (shape a) (shape b)))
```

오른쪽 우선 규칙도 결정적이다. 한 가지 증명은 `evalRight`에 대해 정리 3.2를 되풀이하되 두 오류 경우만 바꾼다. 평가기 없이 바로 증명할 수도 있다. 첫째 유도로 규칙 귀납을 하되, 귀납가정이 같은 자식의 모든 둘째 유도에 대해 성립하게 한다. 각 경우에서 둘째 유도를 역전하면 결론이 같은 꼴인 규칙만 남는다.

예를 들어 첫째 유도가 _R-err_′로, 둘째 유도가 _A-ok_로 끝난다고 하자. $`r`의 귀납가정은 $`r`의 모든 유도가 결과 $`\mathrm{error}(d)`를 낸다고 말한다. 그런데 _A-ok_에는 $`r`에 대해 $`\mathrm{ok}(b)`를 유도하는 전제가 있으므로 이런 마지막 규칙 쌍은 생길 수 없다. 과제 [C03-DET](chapter-03/index.html#C03-DET)에서 전체 증명을 Lean으로 쓴다. 4장과 7장은 정의 3.1의 왼쪽 우선 규칙을 기준으로 삼는다.

# 요약
%%%
tag := "ch03-summary"
number := false
%%%

이 장의 번호 붙은 정의와 정리:

:::table +header
*
  * 번호
  * 진술
  * Lean 이름
*
  * 정의 3.1
  * 규칙 여덟 개로 쓴 첫 오류의 평가
  * `Evaluates`
*
  * 정리 3.2
  * 어떤 결과의 유도가 있으면 평가기가 그 결과를 계산한다.
  * `Evaluates.toEval`
*
  * 정리 3.3
  * 모든 식에 그 계산 결과의 유도가 있으므로 규칙과 평가기가 일치한다.
  * `eval_has_derivation`, `evaluates_iff`
*
  * 따름정리 3.4
  * 환경마다 식의 결과는 꼭 하나다.
  * `evaluates_deterministic`, `evaluates_total`
*
  * 보조정리 3.5
  * 실패하는 전치의 자식은 같은 오류로 실패한다.
  * `trans_error_inv`
:::

이 장에서 쓴 Lean의 구성 요소를 절 순서대로 적었다.

:::table +header
*
  * 구성 요소
  * 하는 일
*
  * `inductive P : … → Prop`
  * 귀납 술어. 규칙마다 생성자 하나를 두고, 그 인자가 전제다.
*
  * `rw [h] at h'`
  * 목표 대신 가정 `h'`의 타입을 바꿔 쓴다.
*
  * 유도 `h`에 쓴 `induction h with`
  * 규칙 귀납. 규칙마다 목표 하나, 전제마다 귀납가정 하나를 준다.
*
  * `cases h : t with`
  * `t`의 값으로 나누고 갈래마다 등식 `h`를 남긴다.
*
  * `↔`와 `∃`의 `⟨…, …⟩`, `∧`의 `.1`, `.2`
  * 두 방향에서 동치를, 증인에서 존재를 만든다. 논리곱을 나눈다.
*
  * `h ▸ t`
  * 등식 `h`로 `t`의 타입을 바꿔 쓴다.
*
  * `.symm`, `.trans`
  * 등식을 뒤집는다. 가운데 항이 같은 두 등식을 잇는다.
*
  * 유도 `h`에 쓴 `cases h with`
  * 역전. `h`를 끝낼 수 있는 규칙마다 경우 하나를 준다.
:::

::::proofExercise "칠판 종합 연습 — R-err에서 왼쪽 성공 전제를 빼면 왜 결정성이 깨지는가"
누군가 규칙 _R-err_를 단순화하겠다며 왼쪽 전제를 지우고 $`\rho \vdash r \Downarrow \mathrm{error}(d)` 하나만으로 $`\rho \vdash l + r \Downarrow \mathrm{error}(d)`를 내는 잘못된 규칙 _R-err-bad_로 바꾸었다고 하자. 2장의 식과 환경 가운데 이제 *서로 다른* 두 결과를 모두 유도하게 되는 반례를 하나 제시하고, 정리 3.2의 어느 갈래가 막히는지 짚어라.

1. 환경 $`\rho_A`($`x \mapsto A`, 모양 $`2\times 3`, $`y \mapsto D`, 모양 $`3\times 1`)에서 `competing` $`= (x + y) + (T(x) + y)`를 잡는다.
2. 왼쪽 자식 $`x + y`에 _L-err_를 적용하면 $`\rho_A \vdash \mathrm{competing} \Downarrow \mathrm{error}(\mathrm{mismatch}(2\times 3, 3\times 1))`이 유도된다.
3. 동시에 오른쪽 자식 $`T(x) + y`에 _R-err-bad_를 적용하면($`x + y`의 성공을 확인하지 않으므로!) $`\rho_A \vdash \mathrm{competing} \Downarrow \mathrm{error}(\mathrm{mismatch}(3\times 2, 3\times 1))`도 함께 유도된다.
4. 따라서 결정성(따름정리 3.4 (a))이 즉시 무너지며, 정리 3.2에서도 `eval ρ l`이 `.error d₁`일 때 `(eval ρ l).bind ...`가 `eval ρ r`로 넘어가지 않으므로 _R-err-bad_ 갈래를 증명할 수 없다!
::::

# 더 읽을거리
%%%
tag := "ch03-further"
number := false
%%%

* 자매 교재 _Programming Languages_, 온라인판, [1장 「Arithmetic Expressions」](https://maokami.github.io/programming-languages/chapter-01/index.html), §1.3 「Evaluation judgments」와 §1.4 「Correspondence and determinacy」 (2026-12-18 열람). 이 장의 판단 표기를 쓰고, 정수 식에서 같은 대응을 두 방향으로 증명한다.
* Anne Baanen, Alexander Bentkamp, Jasmin Blanchette, Xavier Généreux, Johannes Hölzl, Jannis Limperg, [_The Hitchhiker's Guide to Logical Verification_](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf), 2026 데스크톱판, §6.3 「Rule Induction」, §6.5 「Elimination」, §9.3 「Big-Step Semantics」, §9.4 「Properties of the Big-Step Semantics」. Lean의 귀납 술어를 다루고, 큰걸음 의미론의 결정성을 규칙 귀납으로 바로 증명한다. 과제 C03-DET 그대로의 방법이다.
* Tobias Nipkow, Gerwin Klein, [_Concrete Semantics with Isabelle/HOL_](https://concrete-semantics.org/), Springer, 2014, §7.2 「Big-Step Semantics」, 특히 §7.2.3 「Rule Inversion」과 §7.2.5 「Execution in IMP is Deterministic」. 같은 방법을 명령형 언어에, 다른 증명 보조기로 적용한다.

# 연습
%%%
tag := "ch03-exercises"
number := false
%%%

문항마다 종이로 푸는 부분과 Lean으로 푸는 부분이 있다. 시작 파일은 [1장 연습](chapter-01/index.html#ch01-exercises)처럼 복사하고 검사한다. 유도마다 오류를 만드는 규칙과 오류를 넘기기만 하는 규칙을 구별한다.

## C03-TRACE · 다른 실패 유도 읽기 ★
%%%
tag := "C03-TRACE"
%%%

`practiceTree`는 $`T(x+y)`다. 성공 환경에서는 두 이름에 모두 `A`를 준다. 안쪽 합의 원소와 모양을 먼저 적고, 전치한 뒤의 원소 목록을 `traceOkAnswer`에 적는다. 실패 환경에서는 $`x`에 `D`, $`y`에 `A`를 준다. 두 잎에서 시작해 `trace_failure`의 유도 나무를 그린다. 그다음 그 유도에서 오류가 생기는 가로줄과 오류가 전달되는 가로줄을 하나씩 표시한다.

Lean에서는 `traceOkAnswer`를 채우고 `trace_ok`와 `trace_failure`를 증명한다.

```
cp -n exercises/03/C03-TRACE.lean MyC03Trace.lean
python3 check_exercise.py C03-TRACE MyC03Trace.lean
```

힌트: 유도는 아래에서 위로 적는다. 전치의 실패를 결론으로 내는 생성자는 무엇이고, 그 전제는 어느 덧셈 규칙이 채우는가? §3.3의 `example_error`가 같은 꼴이다.

[풀이 ↓](chapter-03/index.html#sol-C03-TRACE)

## C03-RULE · 실패에 규칙 이름 붙이기 ★
%%%
tag := "C03-RULE"
%%%

실패하는 $`E`를 바깥 덧셈의 양쪽에 차례로 놓는다. `leftFail`은 $`E+⟨A⟩`이고 `rightFail`은 $`⟨A⟩+E`다.

```lean
def leftFail : Expr := .add bigE (.lit A)
def rightFail : Expr := .add (.lit A) bigE
```

종이에서는 $`ρ_D`에서 두 식의 유도를 적고, 가로줄마다 규칙 이름을 붙인다. 오류가 생기는 가로줄을 표시하고, 한 나무에만 필요한 판단이 무엇인지 적는다. Lean에서는 두 식에 오류 `dDB`를 주는 `left_fail`과 `right_fail`을 증명한다.

```
cp -n exercises/03/C03-RULE.lean MyC03Rule.lean
python3 check_exercise.py C03-RULE MyC03Rule.lean
```

힌트: 두 나무 모두 §3.3의 유도 `example_error`를 다시 쓴다. `addLeftError`는 오른쪽 식을 명시 인자로 받고, `addRightError`는 왼쪽의 유도를 받는다.

[풀이 ↓](chapter-03/index.html#sol-C03-RULE)

# 과제
%%%
tag := "ch03-homework"
number := false
%%%

과제 C03-BRANCH, C03-ZERO 두 문항은 [2장 과제](chapter-02/index.html#ch02-homework)의 `SExpr`, `seval`과 아래 규칙 `SEvaluates`를 쓴다. `SEvaluates`에는 정의 3.1의 여덟 규칙에 더해 스칼라곱 `scale`을 위한 새 규칙 두 개가 있다.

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

## C03-BRANCH · 정리 3.2와 3.3에 경우 더하기 ★★
%%%
tag := "C03-BRANCH"
%%%

먼저 규칙을 두 줄로 적는다. 자식이 성공하는 경우와 실패하는 경우를 나누어 종이에 추론 규칙을 쓰고, 그 아래에 `do`로 계산 한 단계를 적는다. 그다음 `scaleOk`, `scaleError`, `seval_scale`과 비교한다. 배율이 0일 때도 자식의 유도가 필요한지 확인한다.

두 방향의 기존 경우는 주어져 있다. 정방향에서는 새 규칙마다 전제의 유도에서 얻는 귀납가정을 적고, 그 등식으로 `seval_scale`을 계산한다. 역방향에서는 자식의 계산 결과에 따라 두 경우로 나누고, 자식의 귀납가정을 각 갈래에 맞춘다. Lean에서는 `sorry` 세 개를 채운다.

```
cp -n exercises/03/C03-BRANCH.lean MyC03Branch.lean
python3 check_exercise.py C03-BRANCH MyC03Branch.lean
```

힌트: 스칼라곱도 자식 하나를 받고 성공한 행렬만 바꾼다. 전치 경우에서 출발해 `seval_trans`를 `seval_scale`로, 전치 규칙을 스칼라곱 규칙으로 바꾼다. 스칼라곱 규칙은 배율 `a`를 명시 인자로 받는다.

[풀이 ↓](chapter-03/index.html#sol-C03-BRANCH)

## C03-ZERO · 0을 곱하기 전에 ★★
%%%
tag := "C03-ZERO"
%%%

$`0·(x+⟨B⟩)`는 $`ρ_A`에서 2×3 영행렬을 낸다. 어느 환경에서나 같은 2×3 영행렬을 돌려주도록 바꾸자는 후보를 생각해 보자. 규칙 이름을 들어 $`ρ_D`가 왜 그 후보를 반박하는지 설명한다.

Lean에서는 $`ρ_A`의 성공과 그 원소, $`ρ_D`의 실패 유도, 그리고 결과가 상수 영행렬과 다르다는 사실을 차례로 증명한다.

```
cp -n exercises/03/C03-ZERO.lean MyC03Zero.lean
python3 check_exercise.py C03-ZERO MyC03Zero.lean
```

힌트: `zero_error`의 마지막 규칙은 배율을 보지 않는다. 자식 덧셈의 유도는 §3.3의 `sum_error`처럼 세운다. `zero_const_differs`에서는 두 결과가 같다는 가정을 받아 `cases`로 나눈다.

[풀이 ↓](chapter-03/index.html#sol-C03-ZERO)

## C03-DET · 오른쪽 우선 규칙은 결정적이다 ★★★
%%%
tag := "C03-DET"
%%%

§3.7.2의 오른쪽 우선 규칙 `EvaluatesRight`가 결정적임을 평가기 없이 규칙 귀납으로 증명한다.

종이에서는 같은 덧셈의 두 유도를 끝낼 수 있는 마지막 규칙의 쌍을 나열한다. 쌍마다 어느 귀납가정이 두 결과를 같게 만드는지, 또는 그 쌍이 생길 수 없음을 보이는지 적는다. Lean에서는 `evaluatesRight_deterministic`을 증명한다.

```
cp -n exercises/03/C03-DET.lean MyC03Det.lean
python3 check_exercise.py C03-DET MyC03Det.lean
```

힌트: `induction h₁ generalizing R₂ with`로 시작해 귀납가정이 모든 둘째 결과에 대해 성립하게 한다. 각 경우에서 `h₂`를 `cases`로 푼다. 귀납가정이 두 `.ok` 사이의 등식이나 `.ok`와 `.error` 사이의 등식을 주면, 그 등식에 `cases`를 써서 행렬을 대입하거나 목표를 닫는다.

[풀이 ↓](chapter-03/index.html#sol-C03-DET)

# 풀이
%%%
tag := "ch03-solutions"
number := false
%%%

## C03-TRACE
%%%
tag := "sol-C03-TRACE"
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

## C03-RULE
%%%
tag := "sol-C03-RULE"
%%%

두 나무 모두 $`E` 안의 _A-dim_가 오류를 만들고, 그 위의 _T-err_ 두 개가 넘긴다. 바깥 규칙이 한 번 더 넘긴다. `leftFail`은 _L-err_로 끝나고, 그 전제는 $`E`의 유도 하나뿐이다. 오른쪽 리터럴은 평가하지 않는다. `rightFail`은 _R-err_로 끝나고, 왼쪽 리터럴의 _Lit_ 판단도 필요하다. $`d`는 §3.2의 오류이고, $`E` 위에는 §3.2의 나무가 놓인다.

$$`\dfrac{ρ_D⊢E⇓\mathrm{error}(d)}{ρ_D⊢E+⟨A⟩⇓\mathrm{error}(d)}\;\textsf{L-err}\qquad \dfrac{\dfrac{}{ρ_D⊢⟨A⟩⇓\mathrm{ok}(A)}\;\textsf{Lit}\quad ρ_D⊢E⇓\mathrm{error}(d)}{ρ_D⊢⟨A⟩+E⇓\mathrm{error}(d)}\;\textsf{R-err}`

```lean -keep
theorem left_fail : Evaluates ρD leftFail (.error dDB) :=
  .addLeftError (.lit A) example_error

theorem right_fail : Evaluates ρD rightFail (.error dDB) :=
  .addRightError (.lit A) example_error
```

## C03-BRANCH
%%%
tag := "sol-C03-BRANCH"
%%%

두 규칙은 다음과 같다. 성공 규칙은 자식의 $`\mathrm{ok}(m)` 유도를 받아 $`\mathrm{ok}(a·m)`을 준다. 실패 규칙은 자식의 $`\mathrm{error}(d)` 유도를 받아 같은 $`\mathrm{error}(d)`를 준다. 계산 한 단계는 `do`에서 자식의 행렬 `m`을 받고 다음 줄에 `return scaleMatrix a m`을 쓴다. 배율이 0이어도 두 규칙 모두 자식의 유도를 전제로 요구한다.

$$`\dfrac{ρ⊢e⇓\mathrm{ok}(m)}{ρ⊢a·e⇓\mathrm{ok}(a·m)}\;\textsf{S-ok}\qquad \dfrac{ρ⊢e⇓\mathrm{error}(d)}{ρ⊢a·e⇓\mathrm{error}(d)}\;\textsf{S-err}`

정방향에서는 귀납가정이 자식 계산을 성공이나 오류의 등식으로 바꾼다. 역방향에서는 그 계산의 결과를 먼저 보고 어느 규칙을 쓸지 고른다.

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

## C03-ZERO
%%%
tag := "sol-C03-ZERO"
%%%

후보는 $`ρ_D`에서 무너진다. 자식 덧셈에서 _A-dim_(`addMismatch`)이 먼저 오류를 낸다. 스칼라곱의 실패 규칙(`scaleError`)이 그 오류를 넘기므로 성공은 생길 수 없다. 배율 0도 이 규칙이 받는 배율 가운데 하나다. [C03-BRANCH](chapter-03/index.html#C03-BRANCH)의 대응에 따라 그 오류가 $`ρ_D`에서 이 식의 유일한 결과다.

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

## C03-DET
%%%
tag := "sol-C03-DET"
%%%

`R₂`를 일반화한 채 `h₁`에 규칙 귀납을 하면, 전제마다 같은 자식의 모든 유도에 대해 성립하는 귀납가정을 얻는다. 리터럴과 변수에는 규칙이 하나씩이다. 전치에서는 두 유도가 모두 전치 규칙으로 끝나고, 자식의 귀납가정이 성공과 실패를 가르고 행렬을 같게 만든다. 덧셈에서는 각 유도를 끝낼 수 있는 규칙이 넷이다. 두 유도가 같은 규칙으로 끝나면 귀납가정이 전제의 결과를 같게 만든다. 같은 자식에 성공과 오류를 함께 주는 쌍은 생길 수 없다. _A-ok_와 _A-dim_의 쌍에서는 행렬이 같아지고 모양 조건이 서로 모순된다.

```lean -keep
theorem evaluatesRight_deterministic {ρ : Env} {e : Expr} {R₁ R₂ : Result}
    (h₁ : EvaluatesRight ρ e R₁) (h₂ : EvaluatesRight ρ e R₂) : R₁ = R₂ := by
  induction h₁ generalizing R₂ with
  | lit m => cases h₂; rfl
  | var x => cases h₂; rfl
  | transOk _ ih =>
    cases h₂ with
    | transOk h => cases ih h; rfl
    | transError h => cases ih h
  | transError _ ih =>
    cases h₂ with
    | transOk h => cases ih h
    | transError h => exact ih h
  | addRightError _ _ ih =>
    cases h₂ with
    | addRightError _ hr => exact ih hr
    | addLeftError hr _ => cases ih hr
    | addOk _ hr _ _ => cases ih hr
    | addMismatch _ hr _ => cases ih hr
  | addLeftError _ _ ihR ihL =>
    cases h₂ with
    | addRightError _ hr => cases ihR hr
    | addLeftError _ hl => exact ihL hl
    | addOk hl _ _ _ => cases ihL hl
    | addMismatch hl _ _ => cases ihL hl
  | addOk _ _ hr hc ihL ihR =>
    cases h₂ with
    | addRightError _ hr' => cases ihR hr'
    | addLeftError _ hl' => cases ihL hl'
    | addOk hl' hr' _ _ => cases ihL hl'; cases ihR hr'; rfl
    | addMismatch hl' hr' hne => cases ihL hl'; cases ihR hr'; exact absurd ⟨hr, hc⟩ hne
  | addMismatch _ _ hne ihL ihR =>
    cases h₂ with
    | addRightError _ hr' => cases ihR hr'
    | addLeftError _ hl' => cases ihL hl'
    | addOk hl' hr' hr hc => cases ihL hl'; cases ihR hr'; exact absurd ⟨hr, hc⟩ hne
    | addMismatch hl' hr' _ => cases ihL hl'; cases ihR hr'; rfl
```


```lean -show
end Chapter03
```
