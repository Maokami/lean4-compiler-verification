-- English SHA-256: ea06096296be4dbacc9e278e7e33a24ecc0196a2eb5f9bf480565cca58599ac5
-- Terminology SHA-256: 28b185f1e7bbb65f4a19963a1fea4129e7c2c217f340a66334330796854aeeeb
import VersoManual
import ToyJaxBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "제1부 — 텐서 식의 의미와 검증된 최적화기" =>
%%%
tag := "part-1"
file := "part-1"
number := false
%%%

제1부(1장–5장)는 소스 텐서 식 언어를 세우고, 모든 모양이 맞아떨어질 때와 덧셈이 실패할 때 식의 의미를 각각 정의한 뒤, 평가기와 귀납적 큰걸음 판단이 일치함을 증명하고, 인접한 모든 전치 쌍을 지우는 검증된 순회 최적화기를 완성한다.

# 왜 제1부는 의미와 오류에서 출발하는가
%%%
tag := "part-1-question"
number := false
%%%

배열 컴파일러의 최적화기는 실행 시점의 행렬을 보기 전에 프로그램의 식 나무를 먼저 재작성한다. $`T(T(e)) \longrightarrow e` 같은 재작성이 건전하다고 말하려면 먼저 관찰 가능한 결과가 무엇인지 고정해야 한다.

* 모양 불일치 오류가 없는 전체 모델(1장)에서는 모든 식이 행렬 $`\mathrm{value}\ \rho\ e`를 뜻하며, 전치 두 번을 지우는 일은 좌표 대합 $`\tau(\tau(m)) = m`으로 환원된다.
* 행렬 덧셈이 피연산자 모양을 검사하기 시작하면(2장), 평가는 $`\mathrm{ok}(m)`을 돌려주거나 $`\mathrm{error}(\mathrm{mismatch}(p,q))` 오류로 실패한다. `competing` $`= (x + y) + (T(x) + y)`처럼 두 부분식이 *서로 다른* 오류로 실패할 때는 평가 순서까지 관찰 대상이 된다.
* 평가기 `eval`(2장)과 여덟 개의 평가 규칙 `Evaluates`(3장) 모두에서 왼쪽 우선 첫 오류 전파를 고정하면 의미 동치 $`u \approx v`(4장)가 명확해진다. 두 식이 모든 환경에서 똑같은 행렬 값 *또는* 똑같은 첫 오류를 낼 때만 서로 치환할 수 있다.

:::annotatedFormula
$`\forall e,\quad \mathrm{opt}(e) \approx e \;\land\; \mathrm{NoPair}(\mathrm{opt}(e))`

*의미 동치 보존 (`opt_equiv`, 정리 5.3)*: 모든 환경 $`\rho`에서 $`\mathrm{eval}\ \rho\ (\mathrm{opt}\ e) = \mathrm{eval}\ \rho\ e`가 성립하여 성공 행렬 값과 왼쪽 우선 첫 오류를 모두 지킨다.

*구조적 정규형 (`opt_normal`, 정리 5.5)*: $`\mathrm{opt}(e)`의 어떤 부분식도 $`T(T(d))` 꼴을 남기지 않으므로, 아무것도 최적화하지 않고 의미만 유지하는 항등 패스(`unchanged`)를 명세에서 배제한다.
:::

# 제1부의 장별 의존성과 패스 계약
%%%
tag := "part-1-roadmap"
number := false
%%%

:::table +header
*
  * 장
  * 핵심 산출물 (`Lean 4`)
  * 중심 정리 / 계약
  * 배제되는 반례 후보
*
  * [1장](chapter-01/index.html)
  * `Matrix`, `shape`, `transpose`, `Expr`, `value`
  * 정리 1.5 (`transpose_twice`): $`\tau(\tau(m)) = m`
  * `fakeTranspose` (모양만 맞고 원소를 0으로 덮어쓰는 반례)
*
  * [2장](chapter-02/index.html)
  * `EvalError`, `Result`, `addMatrices`, `eval`
  * 보조정리 2.3 (`addMatrices_ok` / `addMatrices_mismatch`)
  * `evalRight` (`competing`에서 다른 첫 오류 보고)
*
  * [3장](chapter-03/index.html)
  * `Evaluates` ($`\rho \vdash e \Downarrow R`), 역전 보조정리
  * 정리 3.2–3.3 (`evaluates_iff`), 따름정리 3.4 (`evaluates_deterministic`)
  * 겹치거나 누락된 오류 전파 평가 규칙
*
  * [4장](chapter-04/index.html)
  * `Equiv` ($`u \approx v`), `Ctx`, `plug`, `Rewrites`, `Steps`
  * 정리 4.5–4.6 (`Rewrites.sound`, `Steps.sound`)
  * `dupLeft` (원소를 바꾸고 모양 불일치 오류를 숨기는 반례)
*
  * [5장](chapter-05/index.html)
  * `walk`, `cancelPair`, `opt`, `NoPair`
  * 정리 5.2–5.3 (`walk_equiv`, `opt_equiv`), 정리 5.5 (`opt_normal`)
  * `badDrop` (비건전), `unchanged`·`topOnce` (전치 쌍 잔존)
:::

# 제1부에서 도입하는 증명 기법
%%%
tag := "part-1-techniques"
number := false
%%%

:::table +header
*
  * 증명 기법
  * 첫 등장 위치
  * 언제 선택하는가
*
  * *구조체와 함수의 외연적 상등 (`funext`)*
  * 1장 (§1.6, 정리 1.5)
  * 두 행렬의 `rows`, `cols`가 같고 모든 색인 `i, j`에서 `entry i j`가 같음을 증명 항으로 보여 행렬 상등을 보일 때.
*
  * *`Except` 패턴 매칭과 결정 가능한 모양 검사 (`by_cases`)*
  * 2장 (§2.4–2.5)
  * `eval ρ l`을 `.error d`(즉시 단락)와 `.ok a` 생성자로 나누고 `a.rows = b.rows ∧ a.cols = b.cols` 명제의 성립 여부로 가를 때.
*
  * *규칙 귀납 vs 구조적 귀납 (`induction h` vs `induction e`)*
  * 3장 (§3.4–3.5)
  * 유도 `h : Evaluates ρ e R`가 전제로 주어지면 규칙 귀납을, 임의의 식 나무 `e`에 대해 `eval ρ e`의 유도를 세울 때는 구조적 귀납을 사용한다.
*
  * *유도 역전 (`cases h`)*
  * 3장 (§3.6) 및 4장 (§4.6)
  * 결론 판단의 구문 형태로부터 마지막에 쓰일 수 있었던 유일한 생성자와 전제를 역전으로 읽어 낼 때.
*
  * *순회 매개변수화 (`walk f` + 국소 법칙)*
  * 5장 (§5.2–5.4)
  * 식 나무 순회와 국소 합동 재작성 법칙 `cancelPair c ≈ .trans c`를 분리해 리터럴 접기(`foldLiteral`)에 같은 귀납가정을 재사용할 때.
:::
