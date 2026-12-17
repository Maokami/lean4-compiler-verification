-- English SHA-256: 896b2511e0e522e291d1783de3245c33b803ce46262329dac74c3fb1470d8f35
-- Terminology SHA-256: 8089a048151c08189be5636ba2efab684c2b0811bcab3d8cbde256849af6f9e7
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
*이 장에서.* 여덟 가지 첫 오류 평가 규칙을 귀납 술어로 정의하고, 규칙 귀납과 구조적 귀납으로 재귀 평가기 `eval`과의 대응을 증명한 뒤, 역전으로 유도에서 전제를 읽어 낸다.

*선수 지식.* 2장의 덧셈이 있는 식, 결과와 오류, `eval`.

*이어지는 내용.* 4장은 의미 동치를 정의하고 전치 쌍을 지우는 규칙이 값과 첫 오류를 모두 보존함을 증명한다.
:::

*Lean 4* · [ToyJaxBook.Core.Ch03](lean/Ch03.html) (규칙과 유도) · [전체 Lean 소스](lean/index.html)

1장의 값 함수가 이상화된 계산기라면, 이 장의 평가 규칙은 그 계산기의 영수증이다. 계산이 끝났을 때 얻은 행렬이나 오류를 적고, 그 결과를 얻기 위해 어떤 부분식의 결과가 필요했는지도 적는다. 그 영수증을 아래에서 위로 읽어 결과를 검산한 뒤, 계산 함수가 언제나 같은 영수증을 만들 수 있음을 증명한다. 이 장을 마치면 덧셈이 들어간 식의 성공과 실패를 유도 나무로 적고, 그 규칙을 Lean의 귀납 술어로 옮겨 평가 함수와 일치함을 증명할 수 있다.

판단 $`ρ⊢e⇓R`을 “환경 $`ρ`에서 식 $`e`를 평가하면 결과 $`R`을 얻는다”라고 읽는다. $`⇓`의 오른쪽에는 성공과 오류가 모두 올 수 있다. 이 표기는 PL 1장의 평가 판단과 대응 정리, 그리고 _The Hitchhiker’s Guide to Logical Verification_ 9.3절의 큰걸음 의미론에서 가져왔다. 한 판단은 식과 최종 결과를 한데 잇는다. 그 사이에 필요한 계산은 다음 절의 전제로 나타난다.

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

가로줄 위에는 먼저 세워야 할 판단이나 확인할 조건을, 아래에는 그것으로 얻는 판단을 적는다. 위가 비어 있으면 다른 평가 판단 없이 바로 결론을 쓸 수 있다. 같은 글자가 한 규칙 안에 여러 번 나오면 같은 대상을 가리킨다. 특히 전제의 환경 $`ρ`가 결론에도 그대로 나타난다.

*정의 3.1 (첫 오류의 평가).* $`ρ⊢e⇓R`은 다음 여덟 규칙을 유한 번 사용해 결론으로 얻을 수 있다는 뜻이다. $`τ`는 정의 1.1의 행렬 전치다. 덧셈 규칙에서 두 값 $`a,b`가 같은 모양이면 $`\mathrm{sum}(a,b)`는 §2.1에서 정한 좌표별 합이다. $`\mathrm{shape}(a)`는 $`a`의 행과 열 수를 그 순서로 적은 모양이다.

$$`\dfrac{}{ρ⊢⟨m⟩⇓\mathrm{ok}(m)}\;\textsf{Lit}\qquad \dfrac{}{ρ⊢x⇓\mathrm{ok}(ρ(x))}\;\textsf{Var}`

_Lit_은 리터럴 안의 행렬을 꺼낸다. _Var_는 이름을 환경에서 읽는다. 환경이 모든 이름의 값을 주기 때문에 두 규칙에는 오류 경우가 없다. 이름마다 모양이 정해져 있지는 않다. 두 환경에서 _Var_의 결론은 같은 $`x`에 대해 다른 행렬을 돌려줄 수 있다.

$$`\dfrac{ρ⊢e⇓\mathrm{ok}(m)}{ρ⊢T(e)⇓\mathrm{ok}(τ(m))}\;\textsf{T-ok}\qquad \dfrac{ρ⊢e⇓\mathrm{error}(d)}{ρ⊢T(e)⇓\mathrm{error}(d)}\;\textsf{T-err}`

_T-ok_의 가로줄 위에 있는 $`m`은 자식 식의 결과다. 그 자식이 리터럴이든 큰 덧셈이든 행렬을 얻었다는 전제 하나를 세우면 전치할 수 있다. _T-err_에서는 같은 $`d`가 위아래에 등장한다. $`d`는 예전에 수행한 모양 검사의 기록이다. 전치가 오류에 새 모양을 써 넣는 규칙은 없다.

$$`\dfrac{ρ⊢l⇓\mathrm{error}(d)}{ρ⊢l+r⇓\mathrm{error}(d)}\;\textsf{L-err}\qquad \dfrac{ρ⊢l⇓\mathrm{ok}(a)\quad ρ⊢r⇓\mathrm{error}(d)}{ρ⊢l+r⇓\mathrm{error}(d)}\;\textsf{R-err}`

_L-err_로 끝내려면 왼쪽의 실패 유도 하나면 된다. 오른쪽 식 $`r`은 가로줄 아래에 남아 있지만 위에 그 식에 대한 전제가 없다. _R-err_로 끝내려면 왼쪽 성공의 유도와 오른쪽 실패의 유도가 모두 필요하다. 왼쪽의 값 $`a`는 결론에 등장하지 않는다. 그 값이 하는 일은 왼쪽에서 이미 끝내야 할 오류가 없다는 전제를 채우는 것이다.

$$`\dfrac{ρ⊢l⇓\mathrm{ok}(a)\quad ρ⊢r⇓\mathrm{ok}(b)\quad \mathrm{shape}(a)=\mathrm{shape}(b)}{ρ⊢l+r⇓\mathrm{ok}(\mathrm{sum}(a,b))}\;\textsf{A-ok}\qquad \dfrac{ρ⊢l⇓\mathrm{ok}(a)\quad ρ⊢r⇓\mathrm{ok}(b)\quad p=\mathrm{shape}(a), q=\mathrm{shape}(b)\quad p≠q}{ρ⊢l+r⇓\mathrm{error}(\mathrm{mismatch}(p,q))}\;\textsf{A-dim}`

_A-ok_과 _A-dim_에는 행렬을 얻은 판단 두 개와 모양 조건 하나가 있다. 모양이 같다는 것은 두 축이 각각 같다는 뜻이다. 둘 다 같으면 _A-ok_의 좌표별 합에 모든 좌표가 들어맞는다. 하나라도 다르면 _A-dim_로 새 오류를 만든다. 여기서 순서쌍의 첫째 모양은 늘 $`a`에서, 둘째 모양은 늘 $`b`에서 가져온다.

증명할 식을 받았을 때에는 먼저 바깥 마디를 본다. $`T(e)`의 결론이 필요하면 후보는 전치 규칙 두 개다. 그중 어느 규칙을 쓸 수 있는지는 자식에 대한 판단을 세우면 알 수 있다. $`l+r`에서는 우선 왼쪽 자식의 판단을 세운다. 그 결과가 오류면 왼쪽 실패 규칙만 필요하다. 성공을 얻었다면 오른쪽의 결과까지 조사한다. 오른쪽도 성공했을 때에만 모양이 같은지 확인해 마지막 두 규칙 중 하나를 고른다. 규칙을 결론이 정해진 뒤 그 결론의 근거를 찾아 올라가는 데도 쓰고, 작은 식에서 큰 식으로 결과를 찾아 내려가는 데도 쓸 수 있다.

규칙의 가로줄 위에 두 전제를 적은 순서 자체가 평가 순서를 정하지는 않는다. 종이에서 아래 전제를 먼저 읽어도 같은 규칙이다. 왼쪽 우선을 나타내는 결정은 오른쪽 오류 규칙에 _왼쪽 성공_을 요구하고, 왼쪽 오류 규칙에는 _오른쪽 전제_를 두지 않는 데 있다. 두 전파 규칙 모두에서 다른 쪽의 성공 조건을 빼 버리면, 두 자식이 모두 실패할 때 서로 다른 결론을 만들 수 있다. §3.4에서는 현재의 규칙들로 그런 일이 불가능함을 정리로 얻는다.

# 같은 식의 두 유도
%%%
tag := "two-derivations"
%%%

$`ρ_A`에서 먼저 $`x`를 읽어 $`A`를 얻고 리터럴에서 $`B`를 얻는다. 두 모양 $`2×3`이 같으므로 _A-ok_의 결론을 쓸 수 있다. 이 결론을 첫 전치의 전제로, 첫 전치의 결론을 둘째 전치의 전제로 다시 쓴다. 두 전치의 합성에서 정리 1.5의 행렬 법칙을 써서 $`τ(τ(S))`를 $`S`로 읽는다.

$$`\dfrac{\dfrac{\dfrac{\dfrac{}{ρ_A⊢x⇓\mathrm{ok}(A)}\;\textsf{Var}\quad \dfrac{}{ρ_A⊢⟨B⟩⇓\mathrm{ok}(B)}\;\textsf{Lit}\quad 2×3=2×3}{ρ_A⊢x+⟨B⟩⇓\mathrm{ok}(S)}\;\textsf{A-ok}}{ρ_A⊢T(x+⟨B⟩)⇓\mathrm{ok}(τ(S))}\;\textsf{T-ok}}{ρ_A⊢E⇓\mathrm{ok}(τ(τ(S)))}\;\textsf{T-ok}`

이 나무의 맨 아래 판단은 무엇을 계산했는지 한 줄로 알려 준다. 맨 위의 두 잎은 원소의 출처를 기억하게 한다. 가령 $`S`의 둘째 행 첫째 열에 왜 $`2`가 왔느냐고 물으면 _A-ok_까지 올라가 $`A`의 $`1`과 $`B`의 $`1`을 찾는다. 전치 두 번이 그 좌표를 복원한다는 사실은 나무에서 마지막 두 규칙에 해당한다.

$`ρ_D`에서도 변수와 리터럴은 모두 성공한다. 이번에는 $`D`의 $`3×1`과 $`B`의 $`2×3`이 다르다. _A-dim_에서 처음 생긴 오류를 $`d=\mathrm{mismatch}(3×1,2×3)`이라 쓰자. 그 위를 둘러싼 전치 각각에는 _T-err_를 붙인다.

$$`\dfrac{\dfrac{\dfrac{\dfrac{}{ρ_D⊢x⇓\mathrm{ok}(D)}\;\textsf{Var}\quad \dfrac{}{ρ_D⊢⟨B⟩⇓\mathrm{ok}(B)}\;\textsf{Lit}\quad 3×1≠2×3}{ρ_D⊢x+⟨B⟩⇓\mathrm{error}(d)}\;\textsf{A-dim}}{ρ_D⊢T(x+⟨B⟩)⇓\mathrm{error}(d)}\;\textsf{T-err}}{ρ_D⊢E⇓\mathrm{error}(d)}\;\textsf{T-err}`

마지막 두 규칙을 지나도 $`d`에는 안쪽 덧셈의 두 모양이 그대로 들어 있다. $`T(D)`의 모양 $`1×3`이나 $`T(B)`의 모양 $`3×2`가 등장하지 않는 까닭은, 전치가 덧셈의 자식에 각각 붙은 것이 아니라 덧셈의 결과를 기다리기 때문이다. 실패 유도에서 바깥 전치가 둘로 늘어나도 모양 검사는 여전히 덧셈 자리 한 곳에서만 일어난다.

이번에는 이 실패하는 식을 바깥 덧셈의 왼쪽에 놓고 $`E+⟨A⟩`를 만든다. $`ρ_D`에서 바로 위의 유도를 _L-err_의 전제에 붙이면 끝난다. $`⟨A⟩`의 _Lit_ 판단은 참이지만 그 유도의 일부가 아니다. 같은 $`E`를 오른쪽에 놓은 $`⟨A⟩+E`에서는 _R-err_를 쓴다. 이제 왼쪽 리터럴을 읽었다는 판단과 실패한 $`E`의 판단이 둘 다 필요하다. 두 결론의 오류가 같아도 그 결과를 받기까지 필요한 전제는 다르다.

# Lean의 귀납 술어
%%%
tag := "evaluates-predicate"
%%%

정의 3.1의 _A-ok_에서 모양의 등식 하나를 썼지만, Lean에서 그 전제는 행 수와 열 수의 등식 두 개로 나뉜다. _A-dim_의 `¬ (… ∧ …)`는 그 두 등식을 함께 얻을 수 없다는 뜻이다. 행과 열이 _둘 다_ 달라야 한다고 읽으면 §2.1의 한 축만 다른 입력에서 잘못된 규칙이 된다.

정의 3.1을 `Evaluates`로 옮긴다. `Evaluates ρ e R`의 타입은 `Prop`이다. 어떤 값을 계산해 담아 둘 데이터 타입을 만들 때와 같은 `inductive`를 쓰지만, 이번에 생성자가 만드는 것은 평가 판단의 증거다. 예를 들어 `transError`는 자식이 `.error d`를 낸 유도를 받아, 전치 식도 같은 오류를 낸다는 판단의 유도를 만든다. 이처럼 가능한 유도를 생성자로 정해 놓은 술어를 _귀납 술어_라 한다.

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

함수는 행렬 원소를 넣어 실행할 수 있고, 귀납 술어는 끝에 쓴 규칙과 전제 유도를 가리킬 수 있다. 예를 들어 함수에 $`E`와 $`ρ_D`를 주면 같은 모양 오류를 얻지만, 그 결과만 보아서는 어떤 규칙에서 처음 오류가 생겼는지 알 수 없다. 유도에서는 오류를 만든 _A-dim_와 그 오류를 두 번 전달한 _T-err_가 각각 한 마디다. 반대로 유도 나무를 손으로 그리지 않고도 함수로 큰 입력을 검산할 수 있다.

§3.2에서 얻은 두 유도를 §2.4의 입력 `ρA`, `ρD`와 식 `bigE`로 Lean에 적어 보자.

성공 유도의 안쪽 합은 `addOk`로 세운다. 생성자가 요구하는 인자는 변수 유도, 리터럴 유도, 두 축의 등식이다. `rfl` 두 개는 이 입력에서 두 축이 각각 같은 자연수로 계산된다는 증거다. 그다음 두 번 전치해 얻는 유도의 결과를 정리 1.5으로 `.ok S`로 고친다.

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
theorem sum_error : Evaluates ρD sumExpr (.error dDB) :=
  .addMismatch (.var "x") (.lit B) (fun h => by cases h.1)

theorem example_error : Evaluates ρD bigE (.error dDB) :=
  .transError (.transError sum_error)
```

특정한 두 입력에서는 유도와 계산이 같은 답을 냈다. 손으로 그린 나무와 평가기가 모든 식에서 일치하는지는 이제 일반 정리로 보인다.

# 규칙과 계산의 대응
%%%
tag := "rules-and-computation"
%%%

실패하는 $`E`를 두고 누군가 전치가 오류 속의 모양도 뒤집는다고 주장했다고 하자. 그 주장을 받아들이면 함수의 결과가 같아도 평가 규칙의 결론이 달라질 수 있다. 반대로 열이 다를 때 쓸 오류 규칙을 빠뜨렸다면 함수가 오류를 내는 어떤 식에 대해서는 유도를 만들 수 없다. 유도에서 계산으로 갈 수 있는지, 계산에서 유도로 돌아갈 수 있는지를 각각 보아야 한다.

*정리 3.2 (규칙과 계산의 대응).* 모든 환경 $`ρ`, 식 $`e`, 결과 $`R`에 대해 $`ρ⊢e⇓R`일 필요충분조건은 $`\mathrm{eval}\ ρ\ e=R`이다.

## 유도에서 계산으로
%%%
tag := "derivation-to-eval"
%%%

유도가 이미 주어졌으니 그 유도의 마지막 규칙을 본다. 규칙 위의 더 작은 유도에는 정리의 이 방향을 적용할 수 있다고 가정한다. 각 전제의 계산 결과를 알게 되면 바깥 식에 해당하는 `eval` 등식을 펼친다. 식에 대한 귀납을 하면 전치와 덧셈의 가지에서 다시 마지막 규칙을 찾아야 하지만, 유도에 귀납하면 어떤 성공이나 실패가 전제로 주어졌는지가 처음부터 드러난다.

*경우 Lit.* 유도는 $`ρ⊢⟨m⟩⇓\mathrm{ok}(m)`이다. `eval_lit`이 리터럴에 대하여 바로 그 결과를 준다. 전제 유도가 없으므로 이 경우에는 귀납가정이 없다.

*경우 Var.* 유도의 결과는 $`\mathrm{ok}(ρ(x))`이다. `eval_var`에서 같은 환경의 같은 이름을 읽어 그 값을 성공으로 감싼다. 환경에 값이 없어서 멈추는 경우는 정의 1.3의 환경에서는 생기지 않는다.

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

`rw`는 현재 식의 뿌리에 해당하는 계산식을 펼치고 귀납가정으로 앞 결과를 고친다. 왼쪽 오류 가지의 마지막 `rfl`은 오류에서 `bind`가 끝난 계산을 확인한다. 오른쪽까지 도달한 가지에서는 `simp only [Except.bind, ihR]`로 두 번째 계산을 고친다. 그 계산이 성공한 마지막 두 가지에는 모양 검사 등식만 남는다. 4장에서도 주어진 유도의 마지막 규칙부터 나누고 전제마다 귀납가정을 얻는 방식을 쓴다.

## 계산에서 유도로
%%%
tag := "eval-to-derivation"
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

두 방향을 `↔`의 양쪽 증명으로 묶는다. 오른쪽 증명 `fun h => …`가 받는 `h`는 계산 결과의 등식이다. `h ▸ …`는 등식의 왼쪽으로 쓰여 있던 유도 결과를 오른쪽으로 바꾼다. 정리 3.2의 “모든 환경, 식, 결과에 대해”를 Lean에서 `∀ ρ e R, Evaluates ρ e R ↔ eval ρ e = R`로 적을 수 있다. 아래 정리에서는 `ρ`, `e`, `R`을 정리 이름 뒤에 인자로 적었다.

```lean
theorem evaluates_iff {ρ : Env} {e : Expr} {R : Result} :
    Evaluates ρ e R ↔ eval ρ e = R := by
  exact ⟨Evaluates.toEval, fun h => h ▸ eval_has_derivation ρ e⟩
```

:::disclosure
Lean 4 형식화 · `Chapter03.evaluates_iff`

동반 모듈 `ToyJaxBook.Core.Ch03`는 `Evaluates`와 `eval`의 대응을 `evaluates_iff`로 증명한다. [전체 증명 보기](lean/Ch03.html#evaluates_iff).
:::

## 따름 결과 두 개
%%%
tag := "determinism-totality"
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

# 유도에서 읽을 수 있는 것
%%%
tag := "reading-derivations"
%%%

가령 전치 식의 결과가 $`\mathrm{error}(d)`라고 하자. 왜 오류 속의 모양이 그 상태로 남았는지 확인하려면 유도의 맨 아래 규칙을 거꾸로 읽는다. 결론의 식이 전치이므로 끝 규칙은 _T-ok_나 _T-err_다. 결론이 실패이므로 _T-ok_도 배제된다. 남은 _T-err_의 전제를 읽으면 자식이 같은 $`\mathrm{error}(d)`를 냈다는 유도를 꺼낼 수 있다. $`E`에서는 두 번 이 방법을 쓰면 안쪽 덧셈의 오류 유도에 닿는다.

```lean
theorem trans_error_inv {ρ : Env} {e : Expr} {d : Chapter02.EvalError}
    (h : Evaluates ρ (.trans e) (.error d)) : Evaluates ρ e (.error d) := by
  cases h with
  | transError hChild => exact hChild
```

`cases h with`는 `h`를 만든 마지막 생성자로 경우를 나눈다. 유도의 타입에 이미 `.trans e`와 `.error d`가 적혀 있어서, 그 모양과 맞지 않는 생성자는 가지에 나타나지 않는다. 이런 증명을 _역전_이라 한다. §3.4의 귀납은 전제 유도에 일반 정리를 되풀이해 적용했고, 여기의 역전은 마지막 규칙에서 전제 하나를 꺼내는 것으로 충분하다.

오른쪽 우선 규칙도 결정적이고 전체적이다. 정리 3.2의 증명에서 덧셈의 오류 가지를 오른쪽부터 살피도록 고치면 대응을 보일 수 있다. 두 값이 나온 뒤의 모양 검사와 나머지 식의 증명은 그대로 쓴다. 오른쪽 우선 규칙의 대응 증명은 연습으로 남긴다. 4장의 의미 동치와 7장의 정확성 정리는 이 장에서 정한 왼쪽 우선의 결과를 기준으로 삼는다.

# 이 장에서 새로 소개한 Lean 구성 요소
%%%
tag := "constructs-rules"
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
:::

연습 문제는 [연습](chapter-03/index.html#ch03-exercises) 절에, 과제는 [과제](chapter-03/index.html#ch03-homework) 절에 있다.

# 연습
%%%
tag := "ch03-exercises"
number := false
%%%

먼저 손으로 좌표나 유도 나무를 적은 뒤 빈칸을 채운다. 각 결과에서 오류가 처음 생긴 규칙과 이미 생긴 오류를 전달하는 규칙을 구별해 보자. 설치와 시작 파일을 복사해 검사하는 방법은 [1장 연습](chapter-01/index.html#ch01-exercises) 머리의 실습 안내를 따른다.

## C03-TRACE · 다른 실패 유도 읽기
%%%
tag := "C03-TRACE"
%%%

`practiceTree`는 $`T(x+y)`다. 성공 환경에서는 두 이름에 모두 `A`를 준다. 안쪽 합의 원소와 모양을 먼저 적고, 전치를 수행한 뒤의 원소 목록을 `traceOkAnswer`에 적는다. 실패 환경에서는 $`x`에 `D`, $`y`에 `A`를 준다. 두 잎에서 시작해 `trace_failure`의 유도 나무를 그린다. 그다음 그 유도에서 오류가 생기는 가로줄과 오류가 전달되는 가로줄을 하나씩 표시한다.

Lean에서는 `traceOkAnswer`를 채우고 `trace_ok`와 `trace_failure`를 증명한다.

```
cp -n exercises/03/C03-TRACE.lean MyC03Trace.lean
python3 check_exercise.py C03-TRACE MyC03Trace.lean
```

[풀이](chapter-03/index.html#sol-C03-TRACE)

:::disclosure
힌트 · 유도는 아래에서 위로 적는다

`trace_failure`의 목표는 전치 식의 실패다. 어느 생성자가 그런 결론을 만드는가? 그 생성자의 전제에는 어느 덧셈 규칙의 결론이 필요한가? §3.3의 `example_error`가 같은 모양의 유도다.
:::

# 과제
%%%
tag := "ch03-homework"
number := false
%%%

과제는 모두 [2장 과제](chapter-02/index.html#ch02-homework)의 `SExpr`, `seval`과 아래의 규칙 `SEvaluates`를 쓴다. `SEvaluates`에는 정의 3.1의 여덟 규칙에 더해 스칼라곱 `scale`을 위한 두 새 규칙이 있다.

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

## C03-BRANCH · 정리 3.2에 가지 더하기
%%%
tag := "C03-BRANCH"
%%%

먼저 규칙을 두 줄로 적는다. 자식이 성공하는 경우와 실패하는 경우를 나누어 종이에 추론 규칙을 적고, 그 아래에 계산식 하나를 `do`로 적는다. 그다음 `scaleOk`, `scaleError`, `seval_scale`과 대조한다. 배율 0을 주어도 자식의 유도를 요구하는지 확인한다.

두 방향의 이전 가지는 주어진다. 앞 방향에서 새 규칙마다 전제 유도로부터 얻은 귀납가정이 무엇인지 쓴 뒤, 그 등식으로 `seval_scale`을 계산한다. 뒤 방향에서는 자식의 계산 결과에 따라 두 가지로 나누고 자식의 귀납가정을 갈래에 맞게 고친다. Lean에서는 `sorry` 세 개를 채운다.

```
cp -n exercises/03/C03-BRANCH.lean MyC03Branch.lean
python3 check_exercise.py C03-BRANCH MyC03Branch.lean
```

[풀이](chapter-03/index.html#sol-C03-BRANCH)

:::disclosure
힌트 · 전치 가지를 본뜬다

스칼라곱도 자식 하나를 받아 성공한 행렬만 바꾼다. 두 방향 모두 전치 가지에서 `seval_trans`를 `seval_scale`로, 전치 규칙을 스칼라곱 규칙으로 바꾸면 된다. 스칼라곱 규칙은 배율 `a`를 명시적인 인자로 받는다.
:::

## C03-ZERO · 0을 곱하기 전에
%%%
tag := "C03-ZERO"
%%%

$`0·(x+⟨B⟩)`는 $`ρ_A`에서 2×3 영행렬을 낸다. 어떤 환경에서도 같은 2×3 영행렬을 돌려주도록 바꾸는 후보를 생각해 보라. $`ρ_D`가 그 후보를 반박하는 이유를 규칙의 이름과 함께 설명한다.

Lean에서는 $`ρ_A`의 성공과 그 원소, $`ρ_D`의 실패 유도, 그리고 상수 영행렬과 다른 결과를 차례로 증명한다.

```
cp -n exercises/03/C03-ZERO.lean MyC03Zero.lean
python3 check_exercise.py C03-ZERO MyC03Zero.lean
```

[풀이](chapter-03/index.html#sol-C03-ZERO)

:::disclosure
힌트 · 배율보다 자식이 먼저다

`zero_error`의 마지막 규칙은 배율을 보지 않는다. 자식 덧셈의 유도는 §3.3의 `sum_error`와 같은 방법으로 세운다. `zero_const_differs`에서는 두 결과가 같다는 가정을 받아 `cases`로 나누어 본다.
:::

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

## C03-BRANCH
%%%
tag := "sol-C03-BRANCH"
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

## C03-ZERO
%%%
tag := "sol-C03-ZERO"
%%%

그 후보는 $`ρ_D`에서 틀린다. 자식 덧셈에서 _A-dim_(`addMismatch`)이 먼저 오류를 낸다. 스칼라곱의 실패 규칙(`scaleError`)이 그 오류를 전달하므로 성공은 나올 수 없다. 배율 0도 이 규칙이 받는 배율 가운데 하나다. [C03-BRANCH](chapter-03/index.html#C03-BRANCH)의 대응에 따라 $`ρ_D`에서 이 식의 결과는 그 오류 하나뿐이다.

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


```lean -show
end Chapter03
```
