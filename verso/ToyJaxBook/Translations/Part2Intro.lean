-- English SHA-256: 90e2b451c6164020833a292de1ed9a418fedfa3680aae55bb50523cd2a87eda6
-- Terminology SHA-256: 474bf3c016e0d5c68fc080602ff6461882f9368d69d231ddb20e0a73d9c15915
import VersoManual
import ToyJaxBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "제2부 — 스택 기계와 검증된 코드 생성" =>
%%%
tag := "part-2"
file := "part-2"
number := false
%%%

제2부(6장–7장)는 텐서 식 나무를 스택 기계의 평평한 명령열로 코드 생성하고, 제1부 최적화기를 거치기 전과 후의 컴파일된 명령열이 시작 스택에 미리 놓인 값을 건드리지 않은 채 정확히 같은 행렬 값 또는 첫 오류를 계산하는 정확성을 증명한다.

# 식 나무에서 선형 명령열 스트림으로
%%%
tag := "part-2-question"
number := false
%%%

식 평가기는 Lean 자체의 호출 스택을 그대로 빌려 쓴다. $`l + r`을 평가할 때 $`r`이 실행되는 동안 $`l`의 결과는 호스트 변수 안에 보관된다. 반면 목표 스택 기계에는 식 나무가 없다. 네 가지 명령(`load`, `push`, `transpose`, `add`)으로 이루어진 명령열을 하나의 스택 위에서 차례로 실행하며, 필요한 개수보다 행렬이 적으면 소스 언어에는 없던 새로운 오류인 *스택 부족(stack underflow)* 이 발생한다.

코드 생성 $`G(e) = \mathrm{compile}\ e`의 정확성을 빈 시작 스택 $`[]`에만 국한해 진술하면 덧셈 단계의 구조적 귀납에서 즉시 막힌다. $`G(l)`이 $`a`를 쌓고 난 뒤 $`G(r)`이 마주하는 시작 스택은 $`[]`이 아니라 $`[a]`이기 때문이다. 호출자의 어떤 시작 스택 $`s`도 그대로 보존한다는 계약으로 귀납가정을 강화하면 구조적 귀납과 후속 코드 결합이 한꺼번에 풀린다.

:::annotatedFormula
$`\forall s,\quad \mathrm{run}\ \rho\ (G(e))\ s \;=\; \begin{cases}\mathrm{ok}(m :: s) & (\mathrm{eval}\ \rho\ e = \mathrm{ok}(m)),\\ \mathrm{error}(\mathrm{eval}(d)) & (\mathrm{eval}\ \rho\ e = \mathrm{error}(d)).\end{cases}`

*임의 시작 스택 보존 불변식 (`compile_stack`, 정리 7.2)*: 성공 시 생성 코드는 시작 스택 $`s` 위에 $`m` 하나만 올려놓으며, $`s`를 읽거나 덮어쓰지 않고 절대 스택 부족(`stackUnderflow`) 오류로 실패하지 않는다(따름정리 7.3).

*후속 코드 합성성 (`optimized_after`, 정리 7.4)*: `run_append`(정리 6.3)와 `opt_equiv`(정리 5.3)를 결합하면 어떤 후속 코드 $`k` 앞에서도 $`\mathrm{run}\ \rho\ (G(\mathrm{opt}\ e) \mathbin{+\!+} k)\ s = \mathrm{run}\ \rho\ (G(e) \mathbin{+\!+} k)\ s` 정확성이 성립한다.
:::

# 제2부의 장별 의존성과 패스 계약
%%%
tag := "part-2-roadmap"
number := false
%%%

:::table +header
*
  * 장
  * 핵심 산출물 (`Lean 4`)
  * 중심 정리 / 계약
  * 배제되는 반례 후보
*
  * [6장](chapter-06/index.html)
  * `Instr`, `Stack`, `VMError`, `step`, `run`
  * 정리 6.3 (`run_append`): $`\mathrm{run}\ \rho\ (p \mathbin{+\!+} q)\ s = \mathrm{run}\ \rho\ p\ s \gg\!= \mathrm{run}\ \rho\ q`
  * `step`에서 `b :: a :: rest` 패턴 매칭 순서 혼동 (`add` 명령은 맨 위 `b`를 오른쪽, 그 아래 `a`를 왼쪽으로 전달)
*
  * [7장](chapter-07/index.html)
  * `compile`, `compile_stack`, `compiler_correct`, `optimized_after`
  * 정리 7.2 및 7.4, 따름정리 7.3 (`compile_no_underflow`)
  * `rightFirst` (`rightFirst_wrong`, 명제 7.5: 오른쪽 명령열을 먼저 놓으면 `competing`에서 다른 모양 불일치 첫 오류 발생)
:::

# 제2부에서 도입하는 증명 기법
%%%
tag := "part-2-techniques"
number := false
%%%

:::table +header
*
  * 증명 기법
  * 첫 등장 위치
  * 왜 필수적인가
*
  * *누산 상태 일반화 (`induction p generalizing s`)*
  * 6장 (§6.5, 정리 6.3)
  * 첫 명령 `i`를 실행하면 스택이 `s`에서 `next`로 바뀌므로, 뒷부분 `code`에는 원래 `s`가 아니라 `next`에 대한 귀납가정이 필요하다.
*
  * *귀납가정 강화 (`∀ s` 시작 스택 계약)*
  * 7장 (§7.3, 정리 7.2)
  * 빈 스택 따름정리 `compiler_correct`(`s = []`)만으로는 막히는 덧셈 분기에서 `G(r)`의 귀납가정에 `a :: s`를 대입할 수 있게 해 준다.
*
  * *모나드 바인드 분할 (`>>=` / `run_append`)*
  * 6장–7장 (§6.5, §7.3–7.5)
  * `G(l) ++ G(r) ++ [.add]`와 `G(opt e) ++ k` 명령열을 `l`, `r`, `k`의 하위 명령 리스트를 일일이 펼치지 않고 앞부분·뒷부분 경계에서 깔끔하게 쪼갠다.
:::
