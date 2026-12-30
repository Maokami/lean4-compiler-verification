-- English SHA-256: d785d2384ec000d895f7b542fc90b470ffeeeb7dd04b2a46a654a8a430bee0c9
-- Terminology SHA-256: 190c38124d92dac6bc73b13681b91f5f7900cd8f7ffb2b148bc95cbac67fb640
import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Translations.Ch09

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "앞·뒤 시뮬레이션과 정리의 사슬" =>
%%%
tag := "ch10"
file := "chapter-10"
%%%

:::chapterGuide
*이 장에서.* 소스 결과 하나를 기계 상태와 대응시키고, 소스 유도에서 기계 걸음 사슬로 가는 앞으로 시뮬레이션을 증명한다. 기계의 결정성에서 뒤로 시뮬레이션을 이끌어 내고 1–9장의 결과를 하나의 종단간 컴파일러 정리로 묶는다.

*선수 지식.* 3장, 5장, 7–9장.

*이어지는 내용.* 이 장은 책의 마지막 장이다. C10-SCALE 과제가 스칼라곱 줄기를 마무리하며, [Lean 소스](lean/index.html)와 [용어집](glossary/index.html)에 책의 모든 정의와 정리가 모여 있다.
:::

*Lean 4* · [이 장의 Lean 파일](lean/Ch10.html) · [모든 Lean 소스](lean/index.html) · 모듈 `Chapter10` · 실습·과제 5문항 (`C10-DIAGRAM`–`C10-SCALE`)

:::keyTerms
용어 :: 기호 / Lean :: 뜻 :: 첫 등장
대응 관계 :: `Matches k s R σ` :: 성공 `.ok m`을 `⟨k, m :: s⟩`에, 오류 `.error d`를 `fail (eval d)`에 짝짓는 오른쪽 변 조건 :: §10.1
앞으로 시뮬레이션 :: `forward` :: 모든 큰걸음 유도 $`ρ ⊢ e ⇓ R`가 임의의 `k`, `s`에 대해 대응하는 `MStar` 사슬을 만든다는 정리 :: §10.2
뒤로 시뮬레이션 :: `backward` :: `compile e`에서 출발해 `Final` 상태에 닿은 모든 `MStar` 사슬이 유효한 `Evaluates` 유도를 반영한다는 정리 :: §10.3
정리의 사슬 :: `pipeline` :: `Fits`, `HasShape`, `opt`, `compile`, `MStar`를 하나로 묶은 종단간 보장 :: §10.4
:::

검증된 컴파일러는 소스 프로그램과 기계 명령을 한 번에 잇지 않는다. 먼저 완료된 소스 평가 하나를 대상 기계의 유한 걸음 사슬과 연결하고, 그 관계를 뒤집어 끝난 기계 실행이 언제나 정당한 소스 결과를 반영함을 보인다. 8장은 모양 검사를 통과한 식이 오류 없이 평가됨을 보였고, 9장은 스택 기계의 실행을 결정적인 작은걸음 관계로 옮겼다.

*앞·뒤 시뮬레이션은 소스 유도와 작은걸음 기계 사슬을 어떻게 잇고, 완성된 정리의 사슬은 무엇을 보장하는가?*

소스 결과와 기계 상태의 대응을 정의하고, 규칙 귀납으로 앞으로 시뮬레이션을 증명한다. 이어서 기계의 결정성에서 뒤로 시뮬레이션을 얻고, 모양 검사·최적화·코드 생성·작은걸음 실행을 묶는 정리 하나를 완성한다.

:::figureDiagram "ch10-simulation-pipeline"
`Evaluates`, `compile e ++ k`, `MStar`, `Matches k s R σ`, 결정성에서 얻는 뒤로 시뮬레이션, `FlipStep` 반례, 그리고 정리 10.5(`pipeline`)를 한눈에 탐색하는 인터랙티브 시뮬레이션 그림.
:::

:::table +header
*
  * 비교 기준
  * 앞으로 시뮬레이션 (`forward`, 정리 10.2)
  * 뒤로 시뮬레이션 (`backward`, 정리 10.3)
*
  * 출발 가정
  * 소스의 큰걸음 유도 `Evaluates ρ e R`
  * 완료된 목표 기계 실행 `MStar ρ (.run (compile e) s) σ` 및 `Final σ`
*
  * 만들어 내는 존재 증인
  * `MStar`로 도달 가능하고 `Matches k s R σ`를 만족하는 기계 상태 `σ`
  * `Evaluates ρ e R`과 `Matches [] s R σ`를 만족하는 소스 결과 `R`
*
  * 후속 코드 인자 `k`
  * 임의의 `k : List Instr` (부분식 귀납의 합성성에 필수!)
  * 빈 후속 코드 `k = []` (`compile e` 자체의 완료 상태 `σ`가 `Final`이 되도록 분리)
*
  * 핵심 증명 엔진
  * `Evaluates`에 대한 규칙 귀납 (`induction h generalizing k s`)
  * `eval_has_derivation` + `forward`(`k = []`) + `MStar.final_unique` (비결정적 `FlipStep`에서는 붕괴!)
:::

:::table +header
*
  * 앞 장 결과
  * 이 장에서 쓰는 내용
  * Lean 이름
*
  * §3.4–3.5
  * 평가 유도의 규칙 귀납과 `eval`에 대응하는 유도의 존재.
  * `Evaluates`, `eval_has_derivation`
*
  * 정리 5.3
  * 최적화는 모든 식의 값 또는 첫 오류를 보존한다.
  * `opt_equiv`
*
  * 정의 7.1
  * 식을 스택 기계 명령 목록으로 번역한다.
  * `compile`
*
  * 정리 8.6과 8.9
  * 모양 검사를 통과한 식은 오류 없이 평가되고, 최적화는 모양을 지킨다.
  * `safety`, `opt_hasShape`
*
  * 정의 9.1–9.4와 따름정리 9.9
  * 작은걸음 기계 사슬, 최종 상태, 최종 상태의 유일성.
  * `State`, `MStar`, `Final`, `MStar.final_unique`
:::

```lean -show
namespace Chapter10

open Chapter01 (Matrix shape transpose scaleMatrix)
open Chapter02 (Expr Env EvalError Result sumMatrix eval addMatrices_ok
  addMatrices_mismatch S dDB SExpr)
open Chapter03 (Evaluates eval_has_derivation example_ok example_error SEvaluates)
open Chapter04 (A D ρA ρD bigE)
open Chapter05 (opt opt_equiv)
open Chapter06 (Instr Stack VMError ScaleInstr run observeStack)
open Chapter07 (compile)
open Chapter08 (Shape ShapeEnv Fits HasShape fitsA bigE_shape safety opt_hasShape)
open Chapter09 (State MStep MStar Final)
```

# 시뮬레이션 그림: 소스 결과 하나, 기계 여러 걸음
%%%
tag := "simulation-diagram"
%%%

7장은 컴파일러 정확성을 두 함수 `eval`과 `run` 사이의 등식으로 증명했다. 이 방식은 언어가 항상 끝나고 모든 명령이 결정적이어서 가능했다. 9장은 `run`을 작은걸음 관계 `MStar`로 바꾸어 중간 상태를 드러내고 반복 명령까지 담을 수 있는 틀을 마련했다. 이제 3장의 소스 유도 관계 `Evaluates`와 9장의 작은걸음 사슬 `MStar`를 직접 연결한다.

정의 7.1에서 관통 예제 $`E=T(T(x+⟨B⟩))`를 최적화하지 않고 번역한 코드를 살핀다. 생성된 코드는 명령 다섯 개로 이루어진다.

$$`G(E)=[\mathrm{load}\ x,\ \mathrm{push}\ B,\ \mathrm{add},\ \mathrm{transpose},\ \mathrm{transpose}]`

$`G(E)` 뒤에 호출자의 후속 코드 $`k=[\mathrm{transpose}]`를 붙이고 저장된 스택 $`s=[D]`에서 출발한다. 6장과 9장처럼 $`A`와 $`B`는 2×3, $`D`는 3×1이고, $`S=A+B`는 2×3이며 두 행은 $`[-1,0,1]`과 $`[2,3,4]`다. $`x↦A`인 환경 $`ρ_A`에서 큰걸음 유도는 $`\mathrm{ok}(S)`를 낸다. 기계 쪽에서는 다섯 명령이 다섯 걸음을 밟고 후속 코드 $`k` 바로 앞에서 멈춘다.

:::table +header
*
  * 걸음
  * 남은 코드
  * 스택(맨 위부터)
*
  * 0
  * `[load x, push B, add, transpose, transpose, transpose]`
  * `[D]`
*
  * 1
  * `[push B, add, transpose, transpose, transpose]`
  * `[A, D]`
*
  * 2
  * `[add, transpose, transpose, transpose]`
  * `[B, A, D]`
*
  * 3
  * `[transpose, transpose, transpose]`
  * `[S, D]`
*
  * 4
  * `[transpose, transpose]`
  * `[τ(S), D]`
*
  * 5
  * `[transpose]`
  * `[S, D]`
:::

다섯 걸음 뒤 $`τ(τ(S))`는 정리 1.5에 따라 $`S`와 같다. 시뮬레이션이 멈춘 자리를 확인한다. 남은 코드는 호출자의 후속 코드 $`[\mathrm{transpose}]` 그대로이고, 스택은 저장된 $`[D]` 바로 위에 소스 값 $`S`를 올려 둔 $`[S,D]`다. 후속 코드는 아직 시작하지 않았고, 저장된 행렬 $`D`도 그대로 남았다.

이제 $`G(E)++[\mathrm{transpose}]`와 스택 $`[D]`에서 $`ρ_D`($`x↦D`)로 바꾼다. 소스에서는 $`x+⟨B⟩`가 첫 오류 $`d_{DB}=\mathrm{mismatch}(3×1,\,2×3)`를 내고 두 전치가 전달한다. 기계에서는 1걸음이 $`D`를 읽어 $`[D,D]`를, 2걸음이 $`B`를 넣어 $`[B,D,D]`를 만든다. 3걸음 `add`는 $`D`(3×1)와 $`B`(2×3)에 AddError로 $`\mathrm{fail}(\mathrm{eval}(d_{DB}))`에 든다. $`G(E)`의 두 전치와 $`[\mathrm{transpose}]`는 안 돈다.

두 실행은 하나의 기하학적 그림, 곧 *시뮬레이션 그림*을 따른다. 위쪽 변에는 소스 평가 $`ρ ⊢ e ⇓ R`가 놓인다. 아래쪽 변에는 $`⟨G(e)++k,\,s⟩`에서 출발해 어떤 기계 상태 $`σ`에 닿는 유한 걸음 사슬이 놓인다. 오른쪽 변에는 $`k`와 $`s`를 기준으로 $`R`과 $`σ`를 잇는 대응 관계가 놓인다.

```
  source:    (ρ, e)  ────────── Evaluates ──────────▶  R
                │                                      │
          compile e ++ k                          Matches k s
                ▼                                      ▼
  machine:  ⟨G(e) ++ k, s⟩  ────── MStar ──────────▶   σ
```

이 그림의 두 방향은 뜻이 다르다. *앞으로 시뮬레이션*은 위쪽 변($`ρ ⊢ e ⇓ R`)에서 출발해 오른쪽 변을 만족하는 아래쪽 사슬과 상태 $`σ`가 존재함을 증명한다. *뒤로 시뮬레이션*은 $`k=[]`이고 $`σ`가 최종 상태인 완료된 아래쪽 사슬에서 출발해 위쪽 변과 오른쪽 변을 함께 만족하는 소스 결과 $`R`이 존재함을 증명한다.

먼저 오른쪽 변을 정확히 정한다.

*정의 10.1 (소스 결과와 기계 상태의 대응).* 후속 코드 $`k`와 저장된 스택 $`s`를 고정한다. 소스 결과 $`R`이 기계 상태 $`σ`와 *대응*한다($`\mathrm{Matches}\ k\ s\ R\ σ`)는 말은 다음 두 조항 가운데 하나가 성립함을 뜻한다.

* $`R=\mathrm{ok}(m)`이면 $`σ=⟨k,\,m::s⟩`다.
* $`R=\mathrm{error}(d)`이면 $`σ=\mathrm{fail}(\mathrm{eval}(d))`다.

정의 10.1에는 두 가지 핵심이 들어 있다. 첫째, 소스가 성공하면 남은 코드는 후속 코드 $`k` 그대로여야 하고 $`m` 아래에는 저장된 스택 $`s`가 그대로 남아야 한다. 이 조건 덕분에 잘못된 컴파일러가 호출자 명령을 몰래 소비하거나 저장된 스택을 덮어쓰는 일을 막는다. 둘째, 소스가 오류 $`d`를 내면 기계는 $`k`와 $`s`에 상관없이 $`\mathrm{fail}(\mathrm{eval}(d))`에 들어간다. 오류 상태는 남은 코드를 버리며, `Matches`는 어떤 소스 결과도 $`\mathrm{fail}(\mathrm{stackUnderflow}(n))`과 대응시키지 않는다. 따라서 소스 결과와 대응하는 상태는 자동으로 스택 부족이 아니다.

소스 결과에 대한 패턴 매칭으로 `Matches`를 정의하고, 위에서 손으로 추적한 $`E`의 두 끝점을 확인한다.

```lean
def Matches (k : List Instr) (s : Stack) : Result → State → Prop
  | .ok m, σ => σ = .run k (m :: s)
  | .error d, σ => σ = .fail (.eval d)

example : Matches [.transpose] [D] (.ok S) (.run [.transpose] [S, D]) := rfl

example : Matches [.transpose] [D] (.error dDB) (.fail (.eval dDB)) := rfl
```

두 예제는 `Matches`가 `Result` 생성자에 따라 곧바로 등식으로 줄어들므로 `rfl`로 닫힌다. $`R`이 `.ok m`일 때 `Matches k s (.ok m) σ`는 정의상 `σ = .run k (m :: s)`와 같다. $`R`이 `.error d`일 때는 정의상 `σ = .fail (.eval d)`와 같다. 이 정의적 등식 덕분에 뒤따르는 증명에서 `subst`로 중간 상태 변수 `σ`를 깔끔하게 없앨 수 있다.

# 앞으로 시뮬레이션: 유도에 대한 귀납
%%%
tag := "forward-simulation"
%%%

3장의 큰걸음 평가 유도는 부분식의 더 작은 유도들로 분해된다. 앞으로 시뮬레이션은 그 여덟 규칙 각각을 대응하는 기계 걸음 사슬로 바꾼다. 7장과 마찬가지로 귀납가정에서는 후속 코드 $`k`와 저장된 스택 $`s`를 모두 임의로 열어 두어야 한다. $`T(e)`를 번역할 때 부분식 $`e`는 늘어난 후속 코드 $`\mathrm{transpose}::k`와 함께 실행된다. $`l+r`에서는 왼쪽 식 $`l`이 후속 코드 $`G(r)++(\mathrm{add}::k)`와 스택 $`s`로 실행된다. $`l`이 $`a`로 성공하면 오른쪽 식 $`r`이 후속 코드 $`\mathrm{add}::k`와 스택 $`a::s`로 이어진다.

:::annotatedFormula
$`(\rho \vdash e \Downarrow R) \;\Longrightarrow\; \forall k\ s,\; \exists \sigma,\; \langle G(e) \mathbin{+\!+} k,\, s\rangle \to_\rho^* \sigma \;\land\; \mathrm{Matches}\ k\ s\ R\ \sigma`

*일반화된 후속 코드 (`∀ k`)*: 작은걸음 사슬을 손으로 쪼개는 보조정리 없이 `T(e)`에서는 `.transpose :: k`를, `l + r`에서는 `G(r) ++ .add :: k`를 귀납가정 `ih`와 `ihl`에 바로 대입한다.

*일반화된 시작 스택 (`∀ s`)*: `l + r`의 왼쪽 식 `l`이 남긴 더 깊은 스택 `a :: s`를 오른쪽 식 `r`의 귀납가정 `ihr`에 곧바로 대입한다.
:::

*증명 전략.* `h : Evaluates ρ e R`에 대한 *규칙 귀납*으로 `forward`를 증명하되 후속 코드 `k`와 시작 스택 `s`를 *둘 다 일반화*한다(`induction h generalizing k s with`). 왼쪽 부분식이 성공할 때(`hml : Matches ... (.ok a) σl`), `Matches`는 정의상 등식 `σl = .run (compile r ++ .add :: k) (a :: s)`로 줄어들므로 `subst hml`을 실행하면 앞 사슬 `hl`의 도착 상태와 뒤 사슬 `hr'`의 시작 상태가 완전히 똑같아져 `MStar.trans`로 매끄럽게 이어 붙는다.

*정리 10.2 (앞으로 시뮬레이션).* 임의의 $`ρ`, $`e`, $`R`, $`k`, $`s`에 대해 $`ρ ⊢ e ⇓ R`이면 다음을 만족하는 상태 $`σ`가 존재한다.

$$`\langle G(e)++k,\,s\rangle \to_ρ^* σ \quad\text{and}\quad \mathrm{Matches}\ k\ s\ R\ σ.`

_증명._ $`k`와 $`s`를 일반화한 채 $`ρ ⊢ e ⇓ R`의 유도에 대한 규칙 귀납을 쓴다.

* *Lit과 Var.* $`⟨m⟩`이면 $`G(⟨m⟩)++k=\mathrm{push}\ m::k`다. Push 한 걸음으로 $`⟨k,\,m::s⟩`에 닿고 빈 사슬로 마무리하면 $`\mathrm{ok}(m)`과 대응한다. $`x`이면 Load 한 걸음으로 $`⟨k,\,ρ(x)::s⟩`에 닿아 $`\mathrm{ok}(ρ(x))`와 대응한다.
* *TransOk.* $`ρ ⊢ e ⇓ \mathrm{ok}(m)`이라 하자. 후속 코드 $`\mathrm{transpose}::k`와 스택 $`s`로 $`e`의 귀납가정을 적용하면 $`⟨G(e)++(\mathrm{transpose}::k),\,s⟩`에서 $`⟨\mathrm{transpose}::k,\,m::s⟩`로 가는 사슬을 얻는다. 리스트 이어 붙이기를 다시 묶으면 $`(G(e)++[\mathrm{transpose}])++k`가 $`G(e)++(\mathrm{transpose}::k)`와 같아진다. `MStar.trans`로 Trans 한 걸음을 붙이면 $`⟨k,\,τ(m)::s⟩`에 닿아 $`\mathrm{ok}(τ(m))`과 대응한다.
* *TransError.* $`ρ ⊢ e ⇓ \mathrm{error}(d)`라 하자. 후속 코드 $`\mathrm{transpose}::k`와 스택 $`s`로 귀납가정을 적용하면 이미 $`\mathrm{fail}(\mathrm{eval}(d))`에 닿는다. 오류 상태는 어떤 후속 코드 아래에서도 대응하므로, 시작 코드의 괄호만 정리하면 추가 걸음 없이 끝난다.
* *AddLeftError.* $`ρ ⊢ l ⇓ \mathrm{error}(d)`라 하자. 후속 코드 $`G(r)++(\mathrm{add}::k)`와 스택 $`s`로 $`l`의 귀납가정을 적용하면 $`\mathrm{fail}(\mathrm{eval}(d))`에 닿는다. $`((G(l)++G(r))++[\mathrm{add}])++k`를 $`G(l)++(G(r)++(\mathrm{add}::k))`로 다시 묶으면 $`G(r)`나 `add`를 건드리지 않고 닫힌다.
* *AddRightError.* $`ρ ⊢ l ⇓ \mathrm{ok}(a)`이고 $`ρ ⊢ r ⇓ \mathrm{error}(d)`라 하자. 왼쪽 귀납가정은 후속 코드 $`G(r)++(\mathrm{add}::k)`와 스택 $`s`에서 $`⟨G(r)++(\mathrm{add}::k),\,a::s⟩`에 닿는다. 오른쪽 귀납가정은 정확히 그 상태에서 후속 코드 $`\mathrm{add}::k`와 스택 $`a::s`로 이어져 $`\mathrm{fail}(\mathrm{eval}(d))`에 닿는다. `MStar.trans`로 두 사슬을 잇고 시작 코드를 정리한다.
* *AddOk.* $`ρ ⊢ l ⇓ \mathrm{ok}(a)`, $`ρ ⊢ r ⇓ \mathrm{ok}(b)`, $`a.\mathrm{rows}=b.\mathrm{rows}`, $`a.\mathrm{cols}=b.\mathrm{cols}`라 하자. 두 귀납가정은 $`⟨G(r)++(\mathrm{add}::k),\,a::s⟩`와 $`⟨\mathrm{add}::k,\,b::a::s⟩`에 닿는다. `addMatrices_ok`로 $`\mathrm{addMatrices}\ a\ b=\mathrm{ok}(\mathrm{sumMatrix}\ a\ b\ hr\ hc)`이므로 AddOk 걸음이 $`⟨k,\,\mathrm{sumMatrix}\ a\ b\ hr\ hc::s⟩`에 닿는다. `MStar.trans`로 잇는다.
* *AddMismatch.* $`ρ ⊢ l ⇓ \mathrm{ok}(a)`, $`ρ ⊢ r ⇓ \mathrm{ok}(b)`이고 모양이 다르다 하자. 두 귀납가정은 앞과 같이 $`⟨\mathrm{add}::k,\,b::a::s⟩`에 닿는다. 이제 `addMatrices_mismatch`가 $`\mathrm{addMatrices}\ a\ b=\mathrm{error}(\mathrm{mismatch}(\mathrm{shape}\ a,\,\mathrm{shape}\ b))`를 주므로 AddError 한 걸음으로 대응하는 오류 상태에 들어간다. □

Lean 증명을 읽기 전에 `addOk` 가지 안에서 증명 상태가 어떻게 바뀌는지 살핀다. 3장의 `Evaluates.addOk` 선언에서 `l`, `r`, `a`, `b`는 암묵 인자이므로 보통 패턴 `| addOk ... =>`만 쓰면 `r`, `a`, `b`가 숨은 이름으로 남는다. 패턴 `@addOk _ r a b _ _ hr hc ihl ihr`를 쓰면 필요한 암묵 인자 `r`, `a`, `b`에 이름을 붙인다. 쓰지 않는 인자 `l`과 두 자식 유도는 `_`로 넘긴다.

:::table +header
*
  * 전술 적용 뒤
  * 문맥의 핵심 가정
  * 목표 `⊢`
*
  * `| @addOk _ r a b _ _ hr hc ihl ihr =>`
  * `ihl : ∀ k s, ∃ σ, MStar ρ (.run (compile l✝ ++ k) s) σ ∧ Matches k s (.ok a) σ`, `ihr : ∀ k s, ∃ σ, MStar ρ (.run (compile r ++ k) s) σ ∧ Matches k s (.ok b) σ`
  * `∃ σ, MStar ρ (.run (compile (l✝.add r) ++ k) s) σ ∧ Matches k s (.ok (sumMatrix a b hr hc)) σ`
*
  * `obtain ⟨σl, hl, hml⟩ := ...`; `obtain ⟨σr, hr', hmr⟩ := ...`
  * `hl : MStar ρ (.run (compile l✝ ++ (compile r ++ .add :: k)) s) σl`, `hml : Matches (compile r ++ .add :: k) s (.ok a) σl`, `hr' : MStar ρ (.run (compile r ++ .add :: k) (a :: s)) σr`, `hmr : Matches (.add :: k) (a :: s) (.ok b) σr`
  * `∃ σ, MStar ρ (.run (compile (l✝.add r) ++ k) s) σ ∧ Matches k s (.ok (sumMatrix a b hr hc)) σ`
*
  * `subst hml`; `subst hmr`
  * `hl : MStar ρ (.run (compile l✝ ++ (compile r ++ .add :: k)) s) (.run (compile r ++ .add :: k) (a :: s))`, `hr' : MStar ρ (.run (compile r ++ .add :: k) (a :: s)) (.run (.add :: k) (b :: a :: s))`
  * `∃ σ, MStar ρ (.run (compile (l✝.add r) ++ k) s) σ ∧ Matches k s (.ok (sumMatrix a b hr hc)) σ`
*
  * `refine ⟨.run k (sumMatrix a b hr hc :: s), ?_, rfl⟩`
  * 위의 `hl`과 `hr'`가 끝과 시작이 맞물림
  * `MStar ρ (.run (compile (l✝.add r) ++ k) s) (.run k (sumMatrix a b hr hc :: s))`
:::

세 번째 행을 눈여겨본다. `subst` 앞에서는 `hl`이 추상 상태 `σl`에서 끝나고 `hr'`는 `.run (compile r ++ .add :: k) (a :: s)`에서 시작하므로 `MStar.trans hl hr'`의 타입이 맞지 않는다. `hml`을 대입하면 `σl`이 그 중간 상태로 바뀌어 `hl`의 끝과 `hr'`의 시작이 정확히 같아진다. `hmr`를 대입하면 `hr'`의 끝도 마지막 `addOk` 걸음의 시작 상태와 맞물린다. 마지막으로 `simpa [compile, List.append_assoc] using hstep`이 시작 코드 `(compile l ++ compile r ++ [.add]) ++ k`를 `hl`에 맞춘다.

정리 10.2를 Lean으로 증명하고, 3장에서 만든 $`E`의 두 유도에 적용한다.

```lean
theorem forward {ρ : Env} {e : Expr} {R : Result}
    (h : Evaluates ρ e R) (k : List Instr) (s : Stack) :
    ∃ σ, MStar ρ (.run (compile e ++ k) s) σ ∧ Matches k s R σ := by
  induction h generalizing k s with
  | lit m =>
    exact ⟨.run k (m :: s), .step (.push m k s) (.refl (.run k (m :: s))), rfl⟩
  | var x =>
    exact ⟨.run k (ρ x :: s), .step (.load x k s) (.refl (.run k (ρ x :: s))), rfl⟩
  | @transOk _ m _ ih =>
    obtain ⟨σ, hσ, hm⟩ := ih (.transpose :: k) s
    subst hm
    refine ⟨.run k (transpose m :: s), ?_, rfl⟩
    simp only [compile, List.append_assoc, List.cons_append, List.nil_append]
    exact MStar.trans hσ (.step (.trans k m s) (.refl (.run k (transpose m :: s))))
  | transError _ ih =>
    obtain ⟨σ, hσ, hm⟩ := ih (.transpose :: k) s
    refine ⟨σ, ?_, hm⟩
    simpa [compile, List.append_assoc] using hσ
  | addLeftError r _ ih =>
    obtain ⟨σ, hσ, hm⟩ := ih (compile r ++ .add :: k) s
    refine ⟨σ, ?_, hm⟩
    simpa [compile, List.append_assoc] using hσ
  | @addRightError _ r a _ _ _ ihl ihr =>
    obtain ⟨σl, hl, hml⟩ := ihl (compile r ++ .add :: k) s
    obtain ⟨σr, hr, hmr⟩ := ihr (.add :: k) (a :: s)
    subst hml
    refine ⟨σr, ?_, hmr⟩
    simpa [compile, List.append_assoc] using MStar.trans hl hr
  | @addOk _ r a b _ _ hr hc ihl ihr =>
    obtain ⟨σl, hl, hml⟩ := ihl (compile r ++ .add :: k) s
    obtain ⟨σr, hr', hmr⟩ := ihr (.add :: k) (a :: s)
    subst hml
    subst hmr
    refine ⟨.run k (sumMatrix a b hr hc :: s), ?_, rfl⟩
    have hstep := MStar.trans hl (MStar.trans hr'
      (.step (.addOk (addMatrices_ok a b hr hc))
        (.refl (.run k (sumMatrix a b hr hc :: s)))))
    simpa [compile, List.append_assoc] using hstep
  | @addMismatch _ r a b _ _ hne ihl ihr =>
    obtain ⟨σl, hl, hml⟩ := ihl (compile r ++ .add :: k) s
    obtain ⟨σr, hr', hmr⟩ := ihr (.add :: k) (a :: s)
    subst hml
    subst hmr
    refine ⟨.fail (.eval (.shapeMismatch (shape a) (shape b))), ?_, rfl⟩
    have hstep := MStar.trans hl (MStar.trans hr'
      (.step (.addError (addMatrices_mismatch a b hne))
        (.refl (.fail (.eval (.shapeMismatch (shape a) (shape b)))))))
    simpa [compile, List.append_assoc] using hstep

example : ∃ σ, MStar ρA (.run (compile bigE ++ [.transpose]) [D]) σ ∧
    Matches [.transpose] [D] (.ok S) σ :=
  forward example_ok [.transpose] [D]

example : ∃ σ, MStar ρD (.run (compile bigE ++ [.transpose]) [D]) σ ∧
    Matches [.transpose] [D] (.error dDB) σ :=
  forward example_error [.transpose] [D]
```

두 예제는 §10.1의 손계산 두 편에 곧바로 대응한다. 3장에서 이미 `example_ok : Evaluates ρA bigE (.ok S)`와 `example_error : Evaluates ρD bigE (.error dDB)`를 만들어 두었다. 후속 코드 `[.transpose]`와 스택 `[D]`로 `forward`를 호출하면 한 줄 만에 각 소스 유도가 기계 걸음 사슬의 존재 증명으로 바뀐다.

# 뒤로 시뮬레이션: 결정성이 하는 일
%%%
tag := "backward-simulation"
%%%

앞으로 시뮬레이션은 모든 소스 결과가 _어떤_ 기계 실행으로 실현된다고 말한다. 컴파일된 프로그램을 실행하는 처지에서는 이 진술만으로 부족하다. 실제로는 기계에서 생성 코드를 돌려 최종 상태 $`σ`에 도달한 뒤, 그 $`σ`가 소스 프로그램에서 정당화되는지 묻기 때문이다. 만약 대상 기계가 소스를 흉내 낼 수도 있고 엉뚱한 출력을 낼 수도 있다면 앞으로 시뮬레이션은 여전히 참이지만, 실행한 프로그램은 잘못된 결과를 낼 수 있다.

뒤로 시뮬레이션은 이 질문에 답한다. $`G(e)`의 _모든_ 완료된 기계 실행은 $`e`의 정당한 소스 평가를 반영한다. 이 성질을 기계 걸음 사슬 `MStar`에 대한 귀납으로 직접 증명하기는 까다롭다. $`G(l+r)` 실행 도중의 중간 상태는 명령이 반쯤 소비되고 스택에 중간 값이 걸쳐 있어 독립된 소스 식 하나와 맞지 않기 때문이다.

대신 앞에서 증명한 두 가지 구조적 성질을 결합한다.

1. *소스의 전체성*(`eval_has_derivation`, 정리 3.3): 모든 식 $`e`에는 소스 유도 $`ρ ⊢ e ⇓ \mathrm{eval}\ ρ\ e`가 존재한다.
1. *기계의 결정성*(`MStar.final_unique`, 따름정리 9.9): 같은 상태에서 출발해 최종 상태에 도달한 두 사슬은 _정확히 같은_ 최종 상태에 도달한다.

두 성질을 $`k=[]`인 앞으로 시뮬레이션과 묶는다. 앞으로 시뮬레이션은 $`⟨G(e)++[],\,s⟩`에서 $`\mathrm{eval}\ ρ\ e`와 대응하는 $`σ'`까지의 사슬을 준다. `List.append_nil`로 $`++[]`를 지우면 $`⟨G(e),\,s⟩`에서 $`σ'`로 가는 사슬이 된다. $`k=[]`이므로 `Matches [] s`는 $`⟨[],\,m::s⟩`나 $`\mathrm{fail}(\mathrm{eval}(d))`를 만들어 $`σ'`는 최종 상태다. 관찰된 사슬도 $`⟨G(e),\,s⟩`에서 최종 상태 $`σ`에 닿으므로 따름정리 9.9가 $`σ=σ'`를 준다. `Matches`의 $`σ'`를 $`σ`로 바꾸면 끝난다.

*정리 10.3 (뒤로 시뮬레이션).* 모든 환경 $`ρ`, 식 $`e`, 스택 $`s`, 기계 상태 $`σ`에 대해 $`⟨G(e),\,s⟩ \to_ρ^* σ`이고 $`\mathrm{Final}(σ)`이면 다음을 만족하는 소스 결과 $`R`이 존재한다.

$$`ρ ⊢ e ⇓ R \quad\text{and}\quad \mathrm{Matches}\ []\ s\ R\ σ.`

정리 10.3이 $`k=[]`을 요구하는 까닭은 §7.6.3과 같다. 호출자가 $`G(e)` 뒤에 후속 코드 $`k`를 붙이면 $`G(e)++k`의 최종 상태는 $`e`만의 결과가 아니라 후속 코드의 계산까지 담는다. $`k=[]`으로 고정해야 생성 코드 자체의 동작만 떼어 낼 수 있다.

`forward`, `eval_has_derivation`, `List.append_nil`, `MStar.final_unique`로 정리 10.3을 Lean에서 증명한다.

```lean
theorem backward {ρ : Env} {e : Expr} {s : Stack} {σ : State}
    (h : MStar ρ (.run (compile e) s) σ) (hf : Final σ) :
    ∃ R, Evaluates ρ e R ∧ Matches [] s R σ := by
  obtain ⟨σ', hσ', hm⟩ := forward (eval_has_derivation ρ e) [] s
  rw [List.append_nil] at hσ'
  have hf' : Final σ' := by
    cases he : eval ρ e with
    | ok m =>
      rw [he] at hm
      simp only [Matches] at hm
      subst hm
      trivial
    | error d =>
      rw [he] at hm
      simp only [Matches] at hm
      subst hm
      trivial
  exact ⟨eval ρ e, eval_has_derivation ρ e,
    (MStar.final_unique h hσ' hf hf') ▸ hm⟩
```

`rw [List.append_nil] at hσ'` 줄에 주목한다. `k = []`으로 `forward`를 적용하면 가정 `hσ'`의 시작 코드는 `compile e ++ []`로 남고, `h`의 시작 코드는 `compile e`다. `++`는 왼쪽 리스트로 재귀하므로 임의의 식 `e`에서 `compile e ++ []`와 `compile e`는 정의상 같지 않다. `List.append_nil`로 `hσ'`를 고쳐 쓰면 두 시작 상태가 일치해 `MStar.final_unique h hσ' hf hf'`를 바로 적용할 수 있다.

같은 구성(`k = []`의 `forward`와 `eval ρ e` 경우 나눔)에서 따름정리 7.3(`compile_no_underflow`)의 작은걸음 판도 곧바로 얻는다. 생성 코드는 스택 부족을 일으키지 않을 뿐 아니라 언제나 유한 걸음 안에 최종 상태에 닿으며, 그 최종 상태는 결코 `stackUnderflow n`이 아니다.

*따름정리 10.4 (스택 부족 없는 진행).* 모든 $`ρ`, $`e`, $`s`에 대해 $`⟨G(e),\,s⟩ \to_ρ^* σ`인 최종 상태 $`σ`가 존재하며, 모든 $`n`에서 $`σ ≠ \mathrm{fail}(\mathrm{stackUnderflow}(n))`이다.

`eval_has_derivation ρ e`와 `k = []`으로 `forward`를 호출해 따름정리 10.4를 증명한다.

```lean
theorem compiled_progress (ρ : Env) (e : Expr) (s : Stack) :
    ∃ σ, MStar ρ (.run (compile e) s) σ ∧ Final σ ∧
      ∀ n, σ ≠ .fail (.stackUnderflow n) := by
  obtain ⟨σ, hσ, hm⟩ := forward (eval_has_derivation ρ e) [] s
  rw [List.append_nil] at hσ
  cases he : eval ρ e with
  | ok m =>
    rw [he] at hm
    simp only [Matches] at hm
    subst hm
    refine ⟨.run [] (m :: s), hσ, trivial, ?_⟩
    intro n hne
    cases hne
  | error d =>
    rw [he] at hm
    simp only [Matches] at hm
    subst hm
    refine ⟨.fail (.eval d), hσ, trivial, ?_⟩
    intro n hne
    cases hne
```

두 가지 모두 `.run [] (m :: s)`와 `.fail (.eval d)`의 생성자가 `.fail (.stackUnderflow n)`과 다르므로 `cases hne`로 모순이 닫힌다. 정리 10.3과 따름정리 10.4를 합치면 번역된 식의 작은걸음 동작이 완전히 정해진다. 모든 번역 식은 유일한 최종 상태에 닿고, 스택 부족에 빠지지 않으며, 성공과 오류 모두에서 소스 의미론과 일치한다.

# 정리의 사슬: 책의 질문에 대한 답
%%%
tag := "theorem-chain"
%%%

1장은 구체적인 질문으로 문을 열었다. 컴파일러가 입력을 보기도 전에 이웃한 전치 두 개를 지워도 되는지, 그리고 최적화와 번역을 거친 프로그램이 원래 식의 의미를 그대로 계산함을 증명할 수 있는지 물었다. 열 장에 걸쳐 모양 검사기, 최적화기, 코드 생성기, 작은걸음 스택 기계라는 네 구성 요소를 만들고 각 단계의 정리를 증명했다. 이제 이들을 하나의 정리로 엮는다.

가정에서 결론으로 이어지는 중간 사실을 차례로 따라간다. 환경 $`ρ`가 모양 환경 $`Γ`에 맞고(`Fits Γ ρ`) 식 $`e`가 모양 $`sh`로 모양 검사를 통과했다(`HasShape Γ e sh`) 하자.

1. *최적화의 모양 보존*(정리 8.9, `opt_hasShape`): `HasShape Γ (opt e) sh`가 성립한다.
1. *최적화 식의 안전성*(정리 8.6, `safety`): `eval ρ (opt e) = .ok m`이고 `shape m = sh`인 행렬 $`m`이 존재한다.
1. *최적화의 의미 보존*(정리 5.3, `opt_equiv`): `eval ρ (opt e) = eval ρ e`이므로 원래 식도 같은 행렬로 평가되어 `eval ρ e = .ok m`이다.
1. *유도의 존재*(정리 3.3, `eval_has_derivation`): 등식 `eval ρ (opt e) = .ok m`을 큰걸음 유도로 바꾸면 `Evaluates ρ (opt e) (.ok m)`을 얻는다.
1. *앞으로 시뮬레이션*(정리 10.2, `forward`): 모든 후속 코드 $`k`와 저장된 스택 $`s`에서 기계는 $`⟨G(\mathrm{opt}(e))++k,\,s⟩`로부터 유한 걸음 안에 $`⟨k,\,m::s⟩`에 도달한다.

*정리 10.5 (정리의 사슬).* $`\mathrm{Fits}\ Γ\ ρ`이고 $`Γ ⊢ e : sh`라 하자. 그러면 모든 후속 코드 $`k`와 시작 스택 $`s`에 대해 다음을 만족하는 행렬 $`m`이 존재한다.

$$`\mathrm{eval}\ ρ\ e = \mathrm{ok}(m), \qquad \mathrm{shape}(m) = sh, \qquad \langle G(\mathrm{opt}(e))++k,\,s\rangle \to_ρ^* \langle k,\,m::s\rangle.`

정리 10.5의 결론에는 오류가 전혀 등장하지 않는다. 정적 모양 검사가 기계의 첫 걸음 전에 모든 실행 시 모양 불일치를 배제하기 때문이다. 여기에 $`k=[]`이면 따름정리 9.9(`MStar.final_unique`)가 `⟨[], m :: s⟩`를 기계가 도달할 수 있는 _유일한_ 최종 상태로 고정한다.

정리 10.5를 증명해 $`Γ_A`와 $`ρ_A`의 $`E`에 적용하고, 두 구체 실행의 출력을 확인한다.

```lean
theorem pipeline {Γ : ShapeEnv} {ρ : Env} {e : Expr} {sh : Shape}
    (hfit : Fits Γ ρ) (h : HasShape Γ e sh) (k : List Instr) (s : Stack) :
    ∃ m, eval ρ e = .ok m ∧ shape m = sh ∧
      MStar ρ (.run (compile (opt e) ++ k) s) (.run k (m :: s)) := by
  obtain ⟨m, hm, hs⟩ := safety hfit (opt_hasShape h)
  have hsrc : eval ρ e = .ok m := (opt_equiv e ρ).symm.trans hm
  have hderiv : Evaluates ρ (opt e) (.ok m) := hm ▸ eval_has_derivation ρ (opt e)
  obtain ⟨σ, hσ, hmatch⟩ := forward hderiv k s
  simp only [Matches] at hmatch
  subst hmatch
  exact ⟨m, hsrc, hs, hσ⟩

example : ∃ m, eval ρA bigE = .ok m ∧ shape m = (2, 3) ∧
    MStar ρA (.run (compile (opt bigE) ++ [.transpose]) [D])
      (.run [.transpose] [m, D]) :=
  pipeline fitsA bigE_shape [.transpose] [D]
```

$`ρ_A`에서 최적화 코드에 후속 코드 `[.transpose]`를 붙여 스택 `[D]`로 실행한 결과와, $`ρ_D`에서 원래 번역 코드에 같은 후속 코드와 스택을 준 결과를 계산한다.

```lean (name := ch10Runs)
#eval observeStack (run ρA (compile (opt bigE) ++ [.transpose]) [D])
#eval observeStack (run ρD (compile bigE ++ [.transpose]) [D])
```

```leanOutput ch10Runs
Chapter06.Observation.ok [((3, 2), [[-1, 2], [0, 3], [1, 4]]), ((3, 1), [[2], [1], [0]])]
```

```leanOutput ch10Runs
Chapter06.Observation.error (Chapter06.VMError.eval (Chapter02.EvalError.shapeMismatch (3, 1) (2, 3)))
```

첫 번째 출력에서 `compile (opt bigE)`는 정리 10.5에 따라 스택에 `[S, D]`를 남긴다. 이어서 호출자의 후속 코드 `[.transpose]`가 `S`(2×3)를 행이 `[-1, 2]`, `[0, 3]`, `[1, 4]`인 `τ(S)`(3×2)로 전치하고 `D`는 아래에 남긴다. 두 번째 출력에서는 `ρD`가 `ΓA`에 맞지 않아 정리 10.5가 적용되지 않는다. 대신 정리 10.2가 후속 코드 실행 전에 정확한 오류 상태 `shapeMismatch (3, 1) (2, 3)`을 예측한다.

중첩된 덧셈과 안쪽 전치 쌍을 함께 품은 식에서 정리 10.5의 모든 고리가 어떻게 맞물리는지 한눈에 보기 위해, §8.6과 §9.5의 $`e_{\star}=⟨B⟩+T(T(x+⟨B⟩))`를 *후속 코드* $`k=[\mathrm{transpose}]`, 저장된 *스택* $`s=[D]`, 환경 $`Γ_A`·$`ρ_A`에서 끝까지 추적해 보자. 각 패스는 다음 단계에 더 날카로운 불변량을 넘겨주며, $`\mathrm{opt}(e_{\star})=⟨B⟩+(x+⟨B⟩)`에 대한 `forward` 내부에서는 일반화된 매개변수 `(k', s')`가 네 번 서로 다르게 대입되어 개별 `MStar` 부분 사슬들이 서로의 내부 *명령*을 들여다보지 않고도 `MStar.trans`로 끝과 끝을 맞대어 이어진다.

:::table +header
*
  * 파이프라인 고리
  * $`e_{\star}`에 대한 입력 사실
  * 적용 정리 / `(k', s')` 대입
  * 출력 불변량 / `MStar` 전이
*
  * 1. 모양 보존
  * `HasShape ΓA (.add (.lit B) bigE) (2, 3)`
  * `opt_hasShape` (정리 8.9)
  * `HasShape ΓA (⟨B⟩ + (x + ⟨B⟩)) (2, 3)`
*
  * 2. 정적 안전성과 의미 동치
  * `Fits ΓA ρA` 및 최적화된 모양 `(2, 3)`
  * `safety` (8.6) + `opt_equiv` (5.3)
  * `eval ρA e_star = eval ρA (opt e_star) = .ok (B + S)` ($`2\times 3`, 행 $`[[0,1,2],[3,4,5]]`)
*
  * 3. 큰걸음 유도
  * `eval ρA (opt e_star) = .ok (B + S)`
  * `eval_has_derivation` (정리 3.3)
  * `Evaluates ρA (⟨B⟩ + (x + ⟨B⟩)) (.ok (B + S))`
*
  * 4a. `forward` 바깥 왼쪽 `⟨B⟩`
  * `Evaluates ρA ⟨B⟩ (.ok B)`
  * `k₁ = [load x, push B, add, add, transpose]`, `s₁ = [D]`
  * `⟨[push B, load x, push B, add, add, transpose], [D]⟩ →* ⟨k₁, [B, D]⟩`
*
  * 4b. `forward` 안쪽 왼쪽 `x`
  * `Evaluates ρA x (.ok A)`
  * `k₃ = [push B, add, add, transpose]`, `s₃ = [B, D]`
  * `⟨k₁, [B, D]⟩ →* ⟨k₃, [A, B, D]⟩`
*
  * 4c. `forward` 안쪽 오른쪽 `⟨B⟩` + `AddOk`
  * `Evaluates ρA ⟨B⟩ (.ok B)`, `A + B = S`
  * `k₄ = [add, add, transpose]`, `s₄ = [A, B, D]`
  * `⟨k₃, [A, B, D]⟩ →* ⟨k₄, [B, A, B, D]⟩ → ⟨[add, transpose], [S, B, D]⟩`
*
  * 4d. `forward` 바깥 `AddOk` (`pipeline`)
  * 모양 `(2, 3)`의 합 `B + S`
  * `k = [transpose]`, `s = [D]`
  * `⟨[add, transpose], [S, B, D]⟩ → ⟨[transpose], [B + S, D]⟩` (`Matches [.transpose] [D]`)
:::

```lean -keep
def nestedPipelineExpr : Expr := .add (.lit Chapter04.B) bigE

example : ∃ m, eval ρA nestedPipelineExpr = .ok m ∧ shape m = (2, 3) ∧
    MStar ρA (.run (compile (opt nestedPipelineExpr) ++ [.transpose]) [D])
      (.run [.transpose] [m, D]) :=
  pipeline fitsA (.add (.lit Chapter04.B) bigE_shape) [.transpose] [D]

#guard observeStack (run ρA (compile (opt nestedPipelineExpr) ++ [.transpose]) [D]) ==
  .ok [((3, 2), [[0, 3], [1, 4], [2, 5]]), ((3, 1), [[2], [1], [0]])]
```

`pipeline`의 증명은 일곱 줄에 불과하며, 그 간결함이 바로 모듈식 검증의 힘이다. 모양 유도, 최적화 순회, 명령열을 한꺼번에 거대한 귀납으로 엮을 필요가 없었다. 각 장이 깔끔한 인터페이스로 불변량 하나씩을 분리했다. `opt_hasShape`가 모양을, `safety`가 무오류를, `opt_equiv`가 의미를, `eval_has_derivation`이 함수와 규칙을, `forward`가 규칙과 기계 걸음을 맡는다. `opt_hasShape`와 `opt_equiv`를 만족하는 다른 최적화기로 바꾸어도 `pipeline`은 그대로 유지된다.

정리 10.5가 증명하지 _않는_ 범위도 분명히 밝혀 둔다. 어떤 정의에도 명령의 시간이나 공간 비용이 없으므로 실행 속도나 메모리 사용량은 증명 대상이 아니다. 스택 기계가 실제 CPU나 GPU 하드웨어와 같다는 사실도 증명하지 않으며, 부동소수점 반올림, 브로드캐스팅, 행렬곱, 지역 변수 바인딩, 레지스터 할당도 다루지 않는다. Lean은 증명이 열 장에 적은 정의에서 타당하게 따라옴을 검사한다. 그 정의가 신뢰하려는 컴파일러를 정확히 반영하는지는 정의 자체를 읽어 판단한다.

# 실제 컴파일러와의 거리
%%%
tag := "real-compilers"
%%%

우리 컴파일러는 최적화 한 단계와 코드 생성 한 단계뿐이지만, 방금 세운 증명 구조는 산업용 검증 컴파일러와 현대 배열 컴파일러 스택의 뼈대와 같다. 두 세계를 나란히 놓으면 그대로 확장되는 부분과 실제 공학적 복잡성이 시작되는 경계가 드러난다.

## CompCert의 시뮬레이션 사슬
%%%
tag := "compcert-chain"
%%%

CompCert는 Rocq(옛 Coq)으로 정확성 정리를 기계 검사한 최적화 C 컴파일러다. CompCert는 C를 어셈블리로 바로 번역하지 않고 약 스무 개의 중간 언어를 거친다. CompCert C에서 출발해 Clight, Cminor, RTL(레지스터 전송 언어), LTL, Mach를 지나 대상 어셈블리(x86, ARM, RISC-V 등)에 이른다. 각 단계는 전처리 정교화, 명령 선택, 상수 전파, 공통 부분식 제거, 죽은 코드 제거, 레지스터 할당, 스택 프레임 배치 같은 변환을 하나씩 맡는다.

각 단계에는 입력 언어의 작은걸음 의미론과 출력 언어의 작은걸음 의미론을 잇는 앞으로 시뮬레이션 정리가 붙는다. 앞으로 시뮬레이션은 추이적으로 합성된다. 1단계가 $`L_0`을 $`L_1`에서 시뮬레이션하고 2단계가 $`L_1`을 $`L_2`에서 시뮬레이션하면, 두 단계의 합성은 $`L_0`을 $`L_2`에서 시뮬레이션한다. 스무 단계를 차례로 이으면 C에서 어셈블리까지의 종단간 앞으로 시뮬레이션 하나가 나온다. 마지막에 CompCert는 §10.3의 논증을 그대로 적용한다. 외부 입출력 응답이 주어지면 대상 어셈블리 실행은 결정적이므로, 합성된 앞으로 시뮬레이션에서 뒤로 시뮬레이션이 곧바로 따라 나온다. 따라서 컴파일된 어셈블리의 모든 관찰 가능한 동작은 원시 C 프로그램의 정당한 동작이다.

CompCert가 Toy JAX를 훨씬 넘어서는 지점은 의미론의 풍부함이다. C 프로그램은 메모리를 동적 할당하고 별칭을 만들며, 미정의 동작을 포함할 수 있고, 시스템 호출로 외부와 상호작용하며 영원히 실행될 수도 있다. 그래서 CompCert의 `Matches` 관계는 소스와 대상 메모리 블록을 잇는 메모리 단사(memory injection)를 들고 다닌다. 시뮬레이션 그림도 단일 반환값 대신 관찰 가능한 입출력 사건의 무한 추적을 비교한다. 명령 스케줄링이나 죽은 저장 제거 같은 단계에서는 대상의 침묵 걸음이 무한히 돌지 않음도 따로 증명해야 한다. 그래도 단계별 앞으로 시뮬레이션을 합성한 뒤 대상 결정성으로 한 번에 뒤집는 전체 설계는 정리 10.2·10.3과 같다.

## JAX, StableHLO와 XLA
%%%
tag := "jax-xla-stages"
%%%

현대 기계학습 컴파일러도 배열 영역에서 같은 다단계 구조를 쓴다. 파이썬에서 JAX로 수치 함수를 작성하면 JAX는 가속기에서 파이썬 바이트코드를 실행하지 않는다. 먼저 배열 모양과 원소 타입만 추적하는 추상 값으로 함수를 추적한다. 이 단계는 8장의 `shapeOf`에 해당하며 사용자에게 `jax.eval_shape`로 직접 드러난다. 추적 결과는 원시 배열 연산을 담은 타입 있는 함수형 중간 표현인 *jaxpr*다.

이어서 JAX는 jaxpr을 이식 가능한 텐서 연산 방언인 StableHLO로 내리고 XLA(Accelerated Linear Algebra)에 넘긴다. XLA는 수십 개의 패스를 돌린다. 이웃한 전치 제거 같은 대수적 단순화와 행 우선·열 우선 배치 결정이 포함된다. 중간 배열이 장치 메모리를 거치지 않고 레지스터에 머물게 하는 연산자 융합, 버퍼 할당, 그리고 CPU·GPU·TPU용 코드 생성도 뒤따른다.

Toy JAX는 XLA 검증을 어렵게 만드는 요소를 의도적으로 덜어 냈다. 동적 차원, 브로드캐스팅 규칙, 부동소수점 결합법칙 실패($`(a+b)+c`와 $`a+(b+c)`의 반올림 오류), 행렬곱, 병렬 실행 흐름, 하드웨어 메모리 계층이 빠졌다. 그럼에도 열 장의 각 단계는 실제 대응물을 가진다. `shapeOf`는 추상 모양 추론에, `Expr`은 jaxpr에, `opt`는 대수 단순화 패스에, `compile`은 대상 명령 낮추기에 대응한다. `pipeline`은 형식 검증이 배열 컴파일러에서 세우려는 단계 관통 보장의 축소판이다.

# 더 나아가기
%%%
tag := "ch10-going-further"
%%%

## 비결정 명령 하나로 뒤로 시뮬레이션 깨기
%%%
tag := "nondeterministic-counterexample"
%%%

§10.3에서는 앞으로 시뮬레이션(`forward`)과 기계의 결정성(`MStar.final_unique`)에서 뒤로 시뮬레이션(`backward`)을 얻었다. 결정성이 정말 필요했는지, 아니면 결정성 없이도 뒤로 시뮬레이션을 증명할 수 있었는지 규칙 하나를 더해 확인한다.

작은걸음 관계 `MStep`의 `transpose`에 비결정 선택을 하나 추가한다. 확장된 기계는 보통 전치 걸음 외에 전치를 _건너뛰고_ 스택 맨 위 행렬을 그대로 둘 수도 있다. 확장된 한 걸음 관계를 `FlipStep`, 반사·추이 폐포를 `FlipStar`라 부른다.

$$`\dfrac{\sigma \to_ρ \tau}{\sigma \to_ρ^{\mathrm{flip}} \tau}\;\textsf{Base}
\qquad
\dfrac{}{\langle \mathrm{transpose}::c,\,m::s\rangle \to_ρ^{\mathrm{flip}} \langle c,\,m::s\rangle}\;\textsf{Keep}`

`Base`가 `MStep`의 모든 걸음을 포함하므로 어떤 `MStar` 사슬도 곧바로 `FlipStar` 사슬로 올릴 수 있다. 따라서 `FlipStar`에서도 *앞으로 시뮬레이션은 여전히 성립*한다. 모든 소스 유도 $`ρ ⊢ e ⇓ R`에 대응하는 `FlipStar` 실행이 존재한다.

이제 $`ρ_A`($`ρ_A(x)=A`, 2×3)와 빈 스택에서 $`G(T(x))=[\mathrm{load}\ x,\ \mathrm{transpose}]`를 실행한다. 1걸음은 `Base`로 `load x`를 수행해 $`⟨[\mathrm{transpose}],\,[A]⟩`에 닿고, 2걸음은 `Keep`으로 $`⟨[],\,[A]⟩`에 닿는다. 그러나 $`T(x)`의 $`ρ_A` 결과는 $`\mathrm{ok}(τ(A))`뿐이며 $`τ(A)`는 3×2다. $`A`는 2행이고 $`τ(A)`는 3행이므로 $`T(x)`의 어떤 $`R`도 `Matches [] [] R (.run [] [A])`에 맞지 않는다. 앞으로 시뮬레이션은 참인데 뒤로 시뮬레이션은 거짓이다.

`FlipStep`과 `FlipStar`를 형식화하고 반례의 양쪽을 Lean에서 확인한다.

```lean -keep
inductive FlipStep (ρ : Env) : State → State → Prop where
  | base {σ τ : State} : MStep ρ σ τ → FlipStep ρ σ τ
  | keep (c : List Instr) (m : Matrix) (s : Stack) :
      FlipStep ρ (.run (.transpose :: c) (m :: s)) (.run c (m :: s))

inductive FlipStar (ρ : Env) : State → State → Prop where
  | refl (σ : State) : FlipStar ρ σ σ
  | step {σ₁ σ₂ σ₃ : State} :
      FlipStep ρ σ₁ σ₂ → FlipStar ρ σ₂ σ₃ → FlipStar ρ σ₁ σ₃

theorem flipLift {ρ : Env} {σ₁ σ₂ : State} (h : MStar ρ σ₁ σ₂) :
    FlipStar ρ σ₁ σ₂ := by
  induction h with
  | refl σ => exact .refl σ
  | step hs _ ih => exact .step (.base hs) ih

theorem flipForward {ρ : Env} {e : Expr} {R : Result}
    (h : Evaluates ρ e R) (k : List Instr) (s : Stack) :
    ∃ σ, FlipStar ρ (.run (compile e ++ k) s) σ ∧ Matches k s R σ := by
  obtain ⟨σ, hσ, hm⟩ := forward h k s
  exact ⟨σ, flipLift hσ, hm⟩

theorem flipReachBad :
    FlipStar ρA (.run (compile (.trans (.var "x"))) []) (.run [] [A]) :=
  .step (.base (.load "x" [.transpose] []))
    (.step (.keep [] A []) (.refl (.run [] [A])))

theorem flipBackwardFails :
    ¬ ∃ R, Evaluates ρA (.trans (.var "x")) R ∧ Matches [] [] R (.run [] [A]) := by
  intro ⟨R, hderiv, hmatch⟩
  cases hderiv with
  | transOk hx =>
    cases hx
    simp only [Matches] at hmatch
    have hta : A = transpose A := by
      injection hmatch with _ hs
      injection hs
    have hrows := congrArg Matrix.rows hta
    revert hrows
    decide
  | transError hx =>
    cases hx
```

이 반례는 9장 따름정리 9.9의 정확한 역할을 드러낸다. 앞으로 시뮬레이션은 올바른 기계 실행이 _존재한다_는 사실만 보장한다. 결정성은 존재를 유일성으로 바꾸어 `flipReachBad` 같은 빗나간 실행을 차단하고 뒤로 시뮬레이션을 공짜로 내준다. 동시 스케줄링이나 미지정 평가 순서 때문에 대상 기계가 실제로 비결정적이라면 앞으로 시뮬레이션만으로 뒤로 시뮬레이션을 얻을 수 없다. 그럴 때는 뒤로 시뮬레이션을 직접 증명하거나 기계 의미론을 제한해야 한다.

## 프로그램이 멈추지 않을 때 달라지는 것
%%%
tag := "traces-and-nontermination"
%%%

§9.6에서는 `Repeat` 명령 하나만 넣어도 `run` 같은 전체 실행 함수가 깨지지만 작은걸음 관계는 그대로 동작함을 보았다. 소스와 대상이 모두 영원히 실행될 수 있다면 앞·뒤 시뮬레이션은 어떻게 달라지는가?

두 가지가 즉시 바뀐다. 첫째, 시뮬레이션 정리는 더 이상 큰걸음 유도 끝의 최종 상태 `σ`를 기다릴 수 없다. 끝나지 않는 소스 프로그램에는 큰걸음 유도 자체가 없기 때문이다. 대신 두 언어 모두 전이에 *관찰 가능한 사건*(출력이나 외부 함수 호출)을 붙인 작은걸음 관계를 두고, `Matches`는 매 걸음마다 소스 상태와 대상 상태를 잇는 불변량이 된다.

둘째, 앞으로 시뮬레이션은 *무한 머무름(infinite stuttering)* 문제를 막아야 한다. 소스 상태 $`s_1`이 대상 상태 $`t_1`과 대응하고, 소스의 한 걸음 $`s_1 \to s_2`마다 대상이 0번 이상 걸음($`t_1 \to^* t_2`)을 밟는다고 증명했다 하자. 소스가 계속 전진하는데 대상이 영원히 0걸음만 밟을 수 있다면, 무한 실행하는 소스를 멈추거나 갇힌 대상이 시뮬레이션하는 모순이 생긴다.

반대 문제도 일어난다. 소스가 멈춰 있는데 대상이 내부 걸음만 계속 밟을 수 있다면, 끝나는 소스가 침묵 무한 루프에 빠진 대상과 대응할 수 있다. 실제 시뮬레이션 증명은 한쪽만 걸음을 밟을 때마다 엄격히 감소하는 정초 측도(자연수나 순서수)를 내부 걸음에 붙여 두 실패를 모두 차단한다.

# 요약
%%%
tag := "ch10-summary"
number := false
%%%

이 장의 번호 붙은 정의와 정리는 다음과 같다.

:::table +header
*
  * 번호
  * 진술
  * Lean 이름
*
  * 정의 10.1
  * 후속 코드 $`k`와 저장된 스택 $`s`를 기준으로 소스 결과와 기계 상태가 대응한다.
  * `Matches`
*
  * 정리 10.2
  * 앞으로 시뮬레이션: 모든 소스 유도에서 대응하는 기계 상태까지의 작은걸음 사슬이 존재한다.
  * `forward`
*
  * 정리 10.3
  * 뒤로 시뮬레이션: 생성 코드의 모든 완료된 사슬은 정당한 소스 유도와 대응한다.
  * `backward`
*
  * 따름정리 10.4
  * 생성 코드는 언제나 스택 부족이 아닌 최종 상태에 닿는다.
  * `compiled_progress`
*
  * 정리 10.5
  * 정리의 사슬: 모양 검사, 최적화, 번역, 작은걸음 실행이 하나로 맞물린다.
  * `pipeline`
:::

일반 정리 네 개는 5·7·8·9장과 마찬가지로 Lean의 `propext` 공리만 사용한다.

```lean (name := ch10Axioms)
#print axioms forward
#print axioms backward
#print axioms compiled_progress
#print axioms pipeline
```

```leanOutput ch10Axioms
'Chapter10.forward' depends on axioms: [propext]
```

```leanOutput ch10Axioms
'Chapter10.backward' depends on axioms: [propext]
```

```leanOutput ch10Axioms
'Chapter10.compiled_progress' depends on axioms: [propext]
```

```leanOutput ch10Axioms
'Chapter10.pipeline' depends on axioms: [propext]
```

이 장에서 강조한 Lean 구성 요소와 첫 도입 위치다.

:::table +header
*
  * Lean 구성 요소
  * 용도
  * 첫 도입
*
  * `| @addOk _ r a b ... =>`
  * 귀납 가지 안에서 생성자의 암묵 인자에 이름을 붙인다.
  * §10.2 신설
*
  * `List.append_assoc`
  * 번역 코드의 이음매를 다시 묶어 자식 사슬을 이어 붙인다.
  * 7장(§7.3), §10.2에서 작은걸음 사슬에 적용
*
  * `obtain`과 `subst` 조합
  * 존재 상태 증인을 꺼내고 `Matches` 등식을 대입해 사슬을 맞물린다.
  * `obtain`은 §0.7, `subst`는 §7.5, §10.2–10.4에서 시뮬레이션 증인에 결합
*
  * `rw [List.append_nil] at h`
  * 가정 속 `++ []`를 정리해 `MStar.final_unique`의 시작 상태를 맞춘다.
  * `List.append_nil`은 C00-RFL(0장), `rw … at`은 §3.3, §10.3에서 결합
:::

::::proofExercise "칠판 종합 연습 — 왜 앞으로 시뮬레이션은 ∀ k가 필요하고 뒤로 시뮬레이션은 k = []로 고정하는가"
정리 10.2와 정리 10.3 사이에 후속 코드 `k`가 비대칭으로 쓰이는 두 이유를 모두 설명하라. (1) 만약 `forward`를 `k = []`에만 국한해 진술했다면 `forward` 규칙 귀납의 어느 지점에서 막히는가? (2) 반대로 `backward`에서 `[]`를 임의의 후속 코드 `k`로 바꾸어 `MStar ρ (.run (compile e ++ k) s) σ ∧ Final σ → ∃ R, Evaluates ρ e R ∧ Matches k s R σ`라 적으면 왜 명제 자체가 *거짓*이 되는가?

1. `forward`에서 `k = []`로 고정하면 `transOk` 갈래에서 자식 `e`의 귀납가정은 `⟨compile e, s⟩`에서 `⟨[], m :: s⟩`로 가는 사슬만 줄 뿐, `⟨compile e ++ [.transpose], s⟩`에서 `⟨[.transpose], m :: s⟩`로 가는 사슬을 주지 못한다(모든 `MStar` 사슬 뒤에 후속 코드를 덧붙이는 별도 보조정리가 필요해진다). `∀ k`로 일반화하면 그 보조정리 없이 한 번에 해결된다!
2. 반대로 비어 있지 않은 `k = [.transpose]`와 성공하는 식 `e = .lit A`를 잡으면, `compile (.lit A) ++ [.transpose]`가 `Final` 최종 상태 `σ`까지 실행될 때 후속 `.transpose` 명령까지 마저 소비해 `σ = .run [] [transpose A]`에서 멈춘다. 그러나 `Matches [.transpose] [] (.ok A) σ`는 `Final`이 아닌 `σ = .run [.transpose] [A]`를 요구하여 `.run [] [transpose A]`와 일치하지 않는다! `backward`에서 `k = []`로 두어야 `Matches [] s R σ`가 오직 `e`만의 실행을 마친 `Final` 상태와 정확히 맞물린다.
::::

# 더 읽을거리
%%%
tag := "ch10-further"
number := false
%%%

* Xavier Leroy, [_The Formal Verification of Compilers_](https://xavierleroy.org/courses/DSSS-2017/slides.pdf), 강의 슬라이드, DeepSpec Summer School, 2017. 앞으로 시뮬레이션 그림, 결정성에서 얻는 뒤로 시뮬레이션, 머무름 방지를 위한 정초 측도.
* Xavier Leroy, “Formal verification of a realistic compiler”, _Communications of the ACM_ 52(7), 2009, 107–115쪽. CompCert C 컴파일러의 다단계 시뮬레이션 구조와 메모리 모델.
* Tobias Nipkow, Gerwin Klein, [_Concrete Semantics with Isabelle/HOL_](https://concrete-semantics.org/), Springer, 2014, 7–8장. 작은걸음 기계 의미론과 컴파일러 정확성 증명.
* JAX 문서, [_`jax.eval_shape`_](https://docs.jax.dev/en/latest/_autosummary/jax.eval_shape.html). 장치 계산을 실행하지 않고 추적된 배열 프로그램의 모양과 원소 타입을 추론하는 추상 평가.

# 연습
%%%
tag := "ch10-exercises"
number := false
%%%

연습에서는 $`E`의 시뮬레이션 그림을 채우고, 앞으로 시뮬레이션의 리터럴·전치 경우를 직접 증명하며, 뒤로 시뮬레이션의 두 번째 비결정 반례를 만든다.

:::table +header
*
  * 실습 ID
  * 시작 파일
  * 확인 명령
*
  * C10-DIAGRAM
  * `exercises/10/C10-DIAGRAM.lean`
  * `python3 check_exercise.py C10-DIAGRAM MyC10Diagram.lean`
*
  * C10-LIT
  * `exercises/10/C10-LIT.lean`
  * `python3 check_exercise.py C10-LIT MyC10Lit.lean`
*
  * C10-BACK
  * `exercises/10/C10-BACK.lean`
  * `python3 check_exercise.py C10-BACK MyC10Back.lean`
:::

## C10-DIAGRAM · $`E`의 시뮬레이션 그림 채우기 ★
%%%
tag := "C10-DIAGRAM"
%%%

$`ρ_A`와 $`ρ_D`에서 시작 스택 $`[D]`로 $`G(E)++[\mathrm{transpose}]`를 실행할 때 도달하는 두 목표 상태 `diagramStateA`와 `diagramStateD`를 채운다. 각 상태가 `Matches [.transpose] [D]`를 만족함(`diagramMatchA`, `diagramMatchD`)을 보이고, `MStep`과 `MStar` 생성자로 다섯 걸음 `MStar` 사슬 `diagramStepsA`를 직접 구성한다.

```
cp -n exercises/10/C10-DIAGRAM.lean MyC10Diagram.lean
python3 check_exercise.py C10-DIAGRAM MyC10Diagram.lean
```

힌트: 덧셈 걸음에는 `Chapter02.addMatrices_ok Chapter04.A Chapter04.B rfl rfl`을 쓰고, 두 번 전치한 합은 `Chapter01.transpose_twice`로 되돌린다.

[풀이 ↓](chapter-10/index.html#sol-C10-DIAGRAM)

## C10-LIT · 앞으로 시뮬레이션의 리터럴·전치 경우 ★★
%%%
tag := "C10-LIT"
%%%

`Chapter10.forward`를 호출하지 않고 `MStar`, `MStep`, `Matches`에서 직접 `forwardLit`, `forwardTransOk`, `forwardTransError`를 증명한다. 각 정리는 정리 10.2의 가지 하나씩을 떼어 내어 `ih` 분해, `Matches` 대입, `List.append_assoc`로 `compile (.trans e) ++ k`를 정리하는 과정을 연습한다.

```
cp -n exercises/10/C10-LIT.lean MyC10Lit.lean
python3 check_exercise.py C10-LIT MyC10Lit.lean
```

힌트: `forwardTransOk`와 `forwardTransError`에서는 후속 코드 `.transpose :: k`와 스택 `s`로 `ih`를 호출한다.

[풀이 ↓](chapter-10/index.html#sol-C10-LIT)

## C10-BACK · `load`에서 뒤로 시뮬레이션 깨기 ★★
%%%
tag := "C10-BACK"
%%%

시작 파일은 `MStep`에 비결정 규칙 `wrongLoad`(`.load x`가 `ρ x` 대신 `D`를 넣을 수 있음)를 더한 `NdStep`을 정의한다. `ndReachWrong`은 $`ρ_A`에서 `compile (.var "x")`가 최종 상태 `.run [] [D]`에 도달함을 보인다. `ndBackwardFails`는 $`ρ_A`의 `.var "x"` 소스 유도 가운데 `.run [] [D]`와 대응하는 것이 없음을 보이고, `ndForward`는 `NdStar`의 앞으로 시뮬레이션을 증명한다.

```
cp -n exercises/10/C10-BACK.lean MyC10Back.lean
python3 check_exercise.py C10-BACK MyC10Back.lean
```

힌트: `ndBackwardFails`는 `Evaluates`를 역전한 뒤 `injection`으로 `D = Chapter04.A`를 꺼내고 `Matrix.rows`를 `decide`로 비교한다. `ndForward`는 `Chapter10.forward`와 `liftStar`를 결합한다.

[풀이 ↓](chapter-10/index.html#sol-C10-BACK)

# 과제
%%%
tag := "ch10-homework"
number := false
%%%

C10-PIPE 과제는 3·5·8·9장과 정리 10.2를 엮어 종단간 정리 사슬과 유일 최종 상태 따름정리를 직접 증명한다. C10-SCALE 과제는 배율 식의 앞으로 시뮬레이션을 증명해 1장에서 시작한 스칼라곱 줄기를 마무리한다.

:::table +header
*
  * 실습 ID
  * 시작 파일
  * 확인 명령
*
  * C10-PIPE
  * `exercises/10/C10-PIPE.lean`
  * `python3 check_exercise.py C10-PIPE MyC10Pipe.lean`
*
  * C10-SCALE
  * `exercises/10/C10-SCALE.lean`
  * `python3 check_exercise.py C10-SCALE MyC10Scale.lean`
:::

## C10-PIPE · 정리의 사슬 직접 엮기 ★★★
%%%
tag := "C10-PIPE"
%%%

`Chapter10.pipeline`을 호출하지 않고 `Chapter08.safety`, `Chapter08.opt_hasShape`, `Chapter05.opt_equiv`, `Chapter03.eval_has_derivation`, `Chapter10.forward`에서 `compilerChain`을 직접 증명한다. 이어서 $`k=[]`일 때 모양 검사를 통과한 식의 `compile (opt e)`가 도달하는 모든 최종 상태를 `compilerChainFinal`로 고정한다. 그 최종 상태는 `eval ρ e = .ok m`과 `shape m = sh`를 만족하는 `.run [] (m :: s)`뿐이다.

```
cp -n exercises/10/C10-PIPE.lean MyC10Pipe.lean
python3 check_exercise.py C10-PIPE MyC10Pipe.lean
```

힌트: `compilerChainFinal`에서는 `k = []`으로 `compilerChain`을 호출하고 `List.append_nil`로 `++ []`를 정리한 뒤 `MStar.final_unique`를 적용한다.

[풀이 ↓](chapter-10/index.html#sol-C10-PIPE)

## C10-SCALE · 스칼라곱의 앞으로 시뮬레이션 ★★★
%%%
tag := "C10-SCALE"
%%%

[C07-SCALE](chapter-07/index.html#C07-SCALE)의 `scompile`과 [C09-SCALE](chapter-09/index.html#C09-SCALE)의 `ScaleStep`을 써서 `sforward`를 증명한다. [3장 과제](chapter-03/index.html#ch03-homework)의 `SEvaluates` 유도마다 `ScaleMatches`를 만족하는 `ScaleStar` 사슬이 존재한다. `k`와 `s`를 일반화한 규칙 귀납으로 `SEvaluates`의 기본 여덟 규칙과 `scaleOk`·`scaleError`까지 열 규칙을 모두 다룬다.

```
cp -n exercises/10/C10-SCALE.lean MyC10Scale.lean
python3 check_exercise.py C10-SCALE MyC10Scale.lean
```

힌트: 기본 명령 한 걸음은 `.baseOk (.push m [] s)`, `.baseOk (.load x [] s)`, `.baseOk (.trans [] m s)`, `.baseOk (.addOk ...)`, `.baseError (.addError ...)`로 감싼다. `scaleOk`와 `scaleError`는 후속 코드 `.scale a :: k`로 `transOk`·`transError`와 똑같이 처리한다.

[풀이 ↓](chapter-10/index.html#sol-C10-SCALE)

# 풀이
%%%
tag := "ch10-solutions"
number := false
%%%

각 코드 블록을 해당 시작 파일의 import와 open 줄 뒤에 놓는다.

## C10-DIAGRAM
%%%
tag := "sol-C10-DIAGRAM"
%%%

$`ρ_A`에서 `compile bigE`는 다섯 걸음(`load`, `push`, `add`, `transpose`, `transpose`)을 밟아 `[.transpose]`와 `[S, D]`에서 멈추며 `transpose_twice`로 `τ(τ(S))`를 `S`로 되돌린다. $`ρ_D`에서는 세 번째 걸음이 `dDB`로 실패한다.

```lean -keep
def diagramStateA : State := .run [.transpose] [S, D]

def diagramStateD : State := .fail (.eval dDB)

theorem diagramMatchA : Matches [.transpose] [D] (.ok S) diagramStateA := rfl

theorem diagramMatchD : Matches [.transpose] [D] (.error dDB) diagramStateD := rfl

theorem diagramStepsA :
    MStar ρA (.run (compile bigE ++ [.transpose]) [D]) diagramStateA := by
  have h : MStar ρA
      (.run (compile bigE ++ [.transpose]) [D])
      (.run [.transpose] [Chapter01.transpose (Chapter01.transpose S), D]) :=
    .step (.load "x"
        [.push Chapter04.B, .add, .transpose, .transpose, .transpose] [D])
      (.step (.push Chapter04.B
          [.add, .transpose, .transpose, .transpose] [Chapter04.A, D])
        (.step (.addOk (Chapter02.addMatrices_ok Chapter04.A Chapter04.B rfl rfl))
          (.step (.trans [.transpose, .transpose] S [D])
            (.step (.trans [.transpose] (Chapter01.transpose S) [D])
              (.refl (.run [.transpose]
                [Chapter01.transpose (Chapter01.transpose S), D]))))))
  rw [Chapter01.transpose_twice] at h
  exact h
```

## C10-LIT
%%%
tag := "sol-C10-LIT"
%%%

리터럴은 `push` 한 걸음으로 끝난다. 전치에서는 자식이 `k` 앞에 `.transpose :: k` 후속 코드로 실행된다. 자식이 성공하면 `hm` 대입으로 스택 `m :: s`가 드러나 `trans` 한 걸음으로 마무리되고, 자식이 실패하면 같은 오류 상태가 그대로 대응한다.

```lean -keep
theorem forwardLit (ρ : Env) (m : Matrix) (k : List Instr) (s : Stack) :
    ∃ σ, MStar ρ (.run (compile (.lit m) ++ k) s) σ ∧ Matches k s (.ok m) σ :=
  ⟨.run k (m :: s), .step (.push m k s) (.refl (.run k (m :: s))), rfl⟩

theorem forwardTransOk {ρ : Env} {e : Expr} {m : Matrix}
    (k : List Instr) (s : Stack)
    (ih : ∀ k' s', ∃ σ, MStar ρ (.run (compile e ++ k') s') σ ∧
      Matches k' s' (.ok m) σ) :
    ∃ σ, MStar ρ (.run (compile (.trans e) ++ k) s) σ ∧
      Matches k s (.ok (transpose m)) σ := by
  obtain ⟨σ, hσ, hm⟩ := ih (.transpose :: k) s
  subst hm
  refine ⟨.run k (transpose m :: s), ?_, rfl⟩
  simp only [compile, List.append_assoc, List.cons_append, List.nil_append]
  exact MStar.trans hσ (.step (.trans k m s) (.refl (.run k (transpose m :: s))))

theorem forwardTransError {ρ : Env} {e : Expr} {d : EvalError}
    (k : List Instr) (s : Stack)
    (ih : ∀ k' s', ∃ σ, MStar ρ (.run (compile e ++ k') s') σ ∧
      Matches k' s' (.error d) σ) :
    ∃ σ, MStar ρ (.run (compile (.trans e) ++ k) s) σ ∧
      Matches k s (.error d) σ := by
  obtain ⟨σ, hσ, hm⟩ := ih (.transpose :: k) s
  refine ⟨σ, ?_, hm⟩
  simpa [compile, List.append_assoc] using hσ
```

## C10-BACK
%%%
tag := "sol-C10-BACK"
%%%

`wrongLoad` 한 걸음으로 `.run [] [D]`에 닿지만 `Evaluates ρA (.var "x") R`은 `R = .ok A`로 고정된다. 행 수(`3 ≠ 2`)를 비교해 `D = A`를 배제한다. 모든 `MStar` 사슬을 `liftStar`로 올리면 앞으로 시뮬레이션은 유지된다.

```lean -keep
inductive NdStep (ρ : Env) : State → State → Prop where
  | base {σ τ : State} : MStep ρ σ τ → NdStep ρ σ τ
  | wrongLoad (x : String) (c : List Instr) (s : Stack) :
      NdStep ρ (.run (.load x :: c) s) (.run c (D :: s))

inductive NdStar (ρ : Env) : State → State → Prop where
  | refl (σ : State) : NdStar ρ σ σ
  | step {σ₁ σ₂ σ₃ : State} :
      NdStep ρ σ₁ σ₂ → NdStar ρ σ₂ σ₃ → NdStar ρ σ₁ σ₃

theorem liftStar {ρ : Env} {σ₁ σ₂ : State} (h : MStar ρ σ₁ σ₂) :
    NdStar ρ σ₁ σ₂ := by
  induction h with
  | refl σ => exact .refl σ
  | step hs _ ih => exact .step (.base hs) ih

theorem ndReachWrong : NdStar ρA (.run (compile (.var "x")) []) (.run [] [D]) :=
  .step (.wrongLoad "x" [] []) (.refl (.run [] [D]))

theorem ndBackwardFails :
    ¬ ∃ R, Evaluates ρA (.var "x") R ∧ Matches [] [] R (.run [] [D]) := by
  intro ⟨R, hderiv, hmatch⟩
  cases hderiv
  simp only [Matches] at hmatch
  have hda : D = Chapter04.A := by
    injection hmatch with _ hs
    injection hs
  have hrows := congrArg Chapter01.Matrix.rows hda
  revert hrows
  decide

theorem ndForward {ρ : Env} {e : Expr} {R : Result}
    (h : Evaluates ρ e R) (k : List Instr) (s : Stack) :
    ∃ σ, NdStar ρ (.run (compile e ++ k) s) σ ∧ Matches k s R σ := by
  obtain ⟨σ, hσ, hm⟩ := Chapter10.forward h k s
  exact ⟨σ, liftStar hσ, hm⟩
```

## C10-PIPE
%%%
tag := "sol-C10-PIPE"
%%%

`compilerChain`은 `opt_hasShape`, `safety`, `opt_equiv`, `eval_has_derivation`, `forward`를 차례로 엮는다. `k = []`으로 두고 `MStar.final_unique`를 적용하면 최적화 코드의 모든 완료 실행이 유일하게 고정된다.

```lean -keep
theorem compilerChain {Γ : ShapeEnv} {ρ : Env} {e : Expr} {sh : Shape}
    (hfit : Fits Γ ρ) (h : HasShape Γ e sh) (k : List Instr) (s : Stack) :
    ∃ m, eval ρ e = .ok m ∧ shape m = sh ∧
      MStar ρ (.run (compile (opt e) ++ k) s) (.run k (m :: s)) := by
  obtain ⟨m, hm, hs⟩ := Chapter08.safety hfit (Chapter08.opt_hasShape h)
  have hsrc : eval ρ e = .ok m := (Chapter05.opt_equiv e ρ).symm.trans hm
  have hderiv := hm ▸ Chapter03.eval_has_derivation ρ (opt e)
  obtain ⟨σ, hσ, hmatch⟩ := Chapter10.forward hderiv k s
  simp only [Chapter10.Matches] at hmatch
  subst hmatch
  exact ⟨m, hsrc, hs, hσ⟩

theorem compilerChainFinal {Γ : ShapeEnv} {ρ : Env} {e : Expr} {sh : Shape}
    {s : Stack} {σ : State}
    (hfit : Fits Γ ρ) (h : HasShape Γ e sh)
    (hrun : MStar ρ (.run (compile (opt e)) s) σ) (hf : Final σ) :
    ∃ m, eval ρ e = .ok m ∧ shape m = sh ∧ σ = .run [] (m :: s) := by
  obtain ⟨m, hsrc, hs, hsteps⟩ := compilerChain hfit h [] s
  rw [List.append_nil] at hsteps
  have heq := MStar.final_unique hrun hsteps hf trivial
  exact ⟨m, hsrc, hs, heq⟩
```

## C10-SCALE
%%%
tag := "sol-C10-SCALE"
%%%

모든 기본 명령은 한 명령짜리 `MStep` 전제를 받아 `ScaleStep.baseOk`나 `ScaleStep.baseError`로 실행한다. 새로 들어온 `scaleOk`와 `scaleError`는 자식의 후속 코드로 `.scale a :: k`를 넘겨 `transOk`·`transError`와 같은 틀로 닫는다.

```lean -keep
def scompile : SExpr → List ScaleInstr
  | .lit m => [.base (.push m)]
  | .var x => [.base (.load x)]
  | .trans e => scompile e ++ [.base .transpose]
  | .add l r => scompile l ++ scompile r ++ [.base .add]
  | .scale a e => scompile e ++ [.scale a]

inductive ScaleState where
  | run (code : List ScaleInstr) (stack : Stack)
  | fail (err : VMError)

inductive ScaleStep (ρ : Env) : ScaleState → ScaleState → Prop where
  | baseOk {i : Instr} {c : List ScaleInstr} {s t : Stack} :
      MStep ρ (.run [i] s) (.run [] t) →
      ScaleStep ρ (.run (.base i :: c) s) (.run c t)
  | baseError {i : Instr} {c : List ScaleInstr} {s : Stack} {err : VMError} :
      MStep ρ (.run [i] s) (.fail err) →
      ScaleStep ρ (.run (.base i :: c) s) (.fail err)
  | scale (a : Int) (c : List ScaleInstr) (m : Matrix) (s : Stack) :
      ScaleStep ρ (.run (.scale a :: c) (m :: s)) (.run c (scaleMatrix a m :: s))
  | scaleUnderflow (a : Int) (c : List ScaleInstr) :
      ScaleStep ρ (.run (.scale a :: c) []) (.fail (.stackUnderflow 1))

inductive ScaleStar (ρ : Env) : ScaleState → ScaleState → Prop where
  | refl (σ : ScaleState) : ScaleStar ρ σ σ
  | step {σ₁ σ₂ σ₃ : ScaleState} :
      ScaleStep ρ σ₁ σ₂ → ScaleStar ρ σ₂ σ₃ → ScaleStar ρ σ₁ σ₃

theorem ScaleStar.trans {ρ : Env} {σ₁ σ₂ σ₃ : ScaleState}
    (h₁ : ScaleStar ρ σ₁ σ₂) (h₂ : ScaleStar ρ σ₂ σ₃) : ScaleStar ρ σ₁ σ₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

def ScaleMatches (k : List ScaleInstr) (s : Stack) : Result → ScaleState → Prop
  | .ok m, σ => σ = .run k (m :: s)
  | .error d, σ => σ = .fail (.eval d)

theorem sforward {ρ : Env} {e : SExpr} {R : Result}
    (h : SEvaluates ρ e R) (k : List ScaleInstr) (s : Stack) :
    ∃ σ, ScaleStar ρ (.run (scompile e ++ k) s) σ ∧ ScaleMatches k s R σ := by
  induction h generalizing k s with
  | lit m =>
    exact ⟨.run k (m :: s),
      .step (.baseOk (.push m [] s)) (.refl (.run k (m :: s))), rfl⟩
  | var x =>
    exact ⟨.run k (ρ x :: s),
      .step (.baseOk (.load x [] s)) (.refl (.run k (ρ x :: s))), rfl⟩
  | @transOk _ m _ ih =>
    obtain ⟨σ, hσ, hm⟩ := ih (.base .transpose :: k) s
    subst hm
    refine ⟨.run k (Chapter01.transpose m :: s), ?_, rfl⟩
    simp only [scompile, List.append_assoc, List.cons_append, List.nil_append]
    exact ScaleStar.trans hσ
      (.step (.baseOk (.trans [] m s))
        (.refl (.run k (Chapter01.transpose m :: s))))
  | transError _ ih =>
    obtain ⟨σ, hσ, hm⟩ := ih (.base .transpose :: k) s
    refine ⟨σ, ?_, hm⟩
    simpa [scompile, List.append_assoc] using hσ
  | addLeftError r _ ih =>
    obtain ⟨σ, hσ, hm⟩ := ih (scompile r ++ .base .add :: k) s
    refine ⟨σ, ?_, hm⟩
    simpa [scompile, List.append_assoc] using hσ
  | @addRightError _ r a _ _ _ ihl ihr =>
    obtain ⟨σl, hl, hml⟩ := ihl (scompile r ++ .base .add :: k) s
    obtain ⟨σr, hr, hmr⟩ := ihr (.base .add :: k) (a :: s)
    subst hml
    refine ⟨σr, ?_, hmr⟩
    simpa [scompile, List.append_assoc] using ScaleStar.trans hl hr
  | @addOk _ r a b _ _ hr hc ihl ihr =>
    obtain ⟨σl, hl, hml⟩ := ihl (scompile r ++ .base .add :: k) s
    obtain ⟨σr, hr', hmr⟩ := ihr (.base .add :: k) (a :: s)
    subst hml
    subst hmr
    refine ⟨.run k (Chapter02.sumMatrix a b hr hc :: s), ?_, rfl⟩
    have hstep := ScaleStar.trans hl (ScaleStar.trans hr'
      (.step (.baseOk (.addOk (Chapter02.addMatrices_ok a b hr hc)))
        (.refl (.run k (Chapter02.sumMatrix a b hr hc :: s)))))
    simpa [scompile, List.append_assoc] using hstep
  | @addMismatch _ r a b _ _ hne ihl ihr =>
    obtain ⟨σl, hl, hml⟩ := ihl (scompile r ++ .base .add :: k) s
    obtain ⟨σr, hr', hmr⟩ := ihr (.base .add :: k) (a :: s)
    subst hml
    subst hmr
    refine ⟨.fail (.eval (.shapeMismatch (Chapter01.shape a) (Chapter01.shape b))),
      ?_, rfl⟩
    have hstep := ScaleStar.trans hl (ScaleStar.trans hr'
      (.step (.baseError (.addError (Chapter02.addMatrices_mismatch a b hne)))
        (.refl (.fail (.eval
          (.shapeMismatch (Chapter01.shape a) (Chapter01.shape b)))))))
    simpa [scompile, List.append_assoc] using hstep
  | @scaleOk a _ m _ ih =>
    obtain ⟨σ, hσ, hm⟩ := ih (.scale a :: k) s
    subst hm
    refine ⟨.run k (scaleMatrix a m :: s), ?_, rfl⟩
    simp only [scompile, List.append_assoc, List.cons_append, List.nil_append]
    exact ScaleStar.trans hσ
      (.step (.scale a k m s) (.refl (.run k (scaleMatrix a m :: s))))
  | scaleError a _ ih =>
    obtain ⟨σ, hσ, hm⟩ := ih (.scale a :: k) s
    refine ⟨σ, ?_, hm⟩
    simpa [scompile, List.append_assoc] using hσ
```

```lean -show
end Chapter10
```
