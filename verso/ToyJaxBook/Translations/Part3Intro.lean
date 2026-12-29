-- English SHA-256: 0dfb7762b6cdd75a18a429186c3d0af775e9112c50e4c724d72324561aeeb2c1
-- Terminology SHA-256: 48f0d020b084bce409bda40d732e3efdb0f3dc25c79e268700bd44a1dd97a709
import VersoManual
import ToyJaxBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "제3부 — 모양 안전성, 작은걸음 기계와 시뮬레이션" =>
%%%
tag := "part-3"
file := "part-3"
number := false
%%%

제3부(8장–10장)는 컴파일러 아키텍처의 앞단과 뒷단을 동시에 닫는다. 정적 모양 추론과 모양 판단이 행렬 원소를 하나도 읽지 않고 실행 시점 오류를 미리 배제하고, 작은걸음 기계 의미론이 모든 중간 기계 상태를 드러내며, 앞으로·뒤로 시뮬레이션이 1장–9장의 결과를 하나의 정리의 사슬로 묶는다.

# 정적 모양에서 작은걸음 전이까지 검증 고리 닫기
%%%
tag := "part-3-question"
number := false
%%%

제1부와 제2부는 최적화와 컴파일이 모양 불일치 오류까지 포함해 식 나무가 내는 *모든* 결과를 그대로 보존하는 정확성을 증명했다. JAX(`jax.eval_shape`) 같은 실제 배열 컴파일러는 컴파일 시점에 한 걸음 더 앞서 나가고 스택 기계에서는 한 걸음 더 세밀하게 내려간다.

1. *정적 모양 안전성(8장)*: 각 이름에 `(rows, cols)` 쌍만 주는 모양 환경 $`\Gamma`로부터 모양 추론 `shapeOf`와 네 개의 모양 판단 규칙 `HasShape`($`\Gamma \vdash e : sh`)이 행렬 원소를 읽지 않고 호환성을 판정한다. 환경 $`\rho`가 $`\Gamma`에 맞으면(`Fits Γ ρ`) 안전성에 의해 평가는 반드시 모양 $`sh`의 행렬로 성공하며, 최적화기도 $`\Gamma \vdash \mathrm{opt}(e) : sh`를 보존한다.
2. *결정적 작은걸음 기계(9장)*: 재귀 실행 함수 `run`을 명령 한 걸음 전이 $`\sigma \to_\rho \sigma'`(`MStep`)와 여러 걸음 사슬 $`\sigma \to_\rho^* \tau`(`MStar`)로 바꾸면 중간 기계 상태를 직접 다룰 수 있고, 끝나지 않는 명령(`RepeatStep`)으로 확장할 수 있으며, 최종 상태의 결정성과 유일성(`MStar.final_unique`)을 얻는다.
3. *앞으로·뒤로 시뮬레이션과 정리의 사슬(10장)*: 앞으로 시뮬레이션은 모든 큰걸음 소스 유도를 대응하는 `MStar` 사슬로 옮기고, 기계 결정성은 앞으로 시뮬레이션을 뒤로 시뮬레이션으로 뒤집어 *모든* 완료된 기계 실행이 소스 유도로 정당화되게 하며, `pipeline`(정리 10.5)은 네 개의 검증된 단계를 일곱 줄의 증명 항으로 조립한다.

:::annotatedFormula
$`\mathrm{Fits}\ \Gamma\ \rho \;\land\; (\Gamma \vdash e : sh) \;\Longrightarrow\; \exists m,\; \mathrm{eval}\ \rho\ e = \mathrm{ok}(m) \;\land\; \mathrm{shape}(m) = sh \;\land\; \langle G(\mathrm{opt}(e)) \mathbin{+\!+} k,\, s\rangle \to_\rho^* \langle k,\, m :: s\rangle`

*정적 전제 (`Fits Γ ρ` 및 `HasShape Γ e sh`)*: 실행 전에 모양만으로 한 번 확인하며, 모든 평가 오류(`EvalError`)와 기계 오류(`VMError`)를 원천 배제한다.

*정리의 사슬 (`pipeline`, 정리 10.5)*: 최적화되고 컴파일된 명령열은 시작 스택 $`s`를 건드리지 않은 채 모양 $`sh`의 정확한 소스 행렬 $`m`을 그 위에 올려놓고 후속 코드 $`k` 앞에서 결정적으로 멈춘다.
:::

# 제3부의 장별 의존성과 패스 계약
%%%
tag := "part-3-roadmap"
number := false
%%%

:::table +header
*
  * 장
  * 핵심 산출물 (`Lean 4`)
  * 중심 정리 / 계약
  * 드러나는 반례 후보 및 경계
*
  * [8장](chapter-08/index.html)
  * `ShapeEnv`, `shapeOf`, `HasShape`, `Fits`
  * 정리 8.4 (`hasShape_iff`), 8.6 (`safety`), 8.7 (`complete`), 8.9 (`opt_hasShape`), 따름정리 8.10 (`compiled_safe`)
  * 맞지 않는 환경 $`\rho_D` 실행(`¬ Fits ΓA ρD`), 오른쪽 우선 정적 첫 오류 예측 불일치(`C08-ERROR`)
*
  * [9장](chapter-09/index.html)
  * `State`, `MStep`, `MStar`, `Final`
  * 정리 9.6 (`MStep.deterministic`), 9.7–9.8 (`mstep_iff_step`, `run_ok_iff`, `run_error_iff`), 따름정리 9.9 (`MStar.final_unique`)
  * 겹치는 스택 부족 조건($`|s| \le 2`), 전체 함수 `run`을 막는 무한 반복 `RepeatStep`
*
  * [10장](chapter-10/index.html)
  * `Matches`, `forward`, `backward`, `compiled_progress`, `pipeline`
  * 정리 10.2 (`forward`), 10.3 (`backward`), 10.5 (`pipeline`), 따름정리 10.4 (`compiled_progress`)
  * 비결정적 `FlipStep.keep` 및 `NdStep.wrongLoad` 반례 (앞으로 시뮬레이션은 성립하나 뒤로 시뮬레이션은 붕괴!)
:::

# 제3부에서 도입하는 증명 기법
%%%
tag := "part-3-techniques"
number := false
%%%

:::table +header
*
  * 증명 기법
  * 첫 등장 위치
  * 왜 산업용 컴파일러 검증으로 확장되는가
*
  * *보조 불변식을 함께 싣는 존재 명제 (`∃ m, eval = ok m ∧ shape m = s`)*
  * 8장 (§8.4, 정리 8.6)
  * 결론 안에 `shape m = s`가 귀납가정으로 함께 들어 있지 않으면 `add` 생성자 분기에서 좌우 값의 모양이 같다는 사실을 끌어낼 수 없다.
*
  * *반사·추이 폐포와 최종 상태에서의 합류성* (`Final`)
  * 9장 (§9.3–9.4, 따름정리 9.9)
  * 한 걸음 전이 기술을 전체성 증명과 분리하고, 같은 시작 상태에서 끝난 모든 여러 걸음 실행의 최종 상태를 하나로 묶는다.
*
  * *후속 코드·스택을 일반화한 앞으로 시뮬레이션과 결정성 역전*
  * 10장 (§10.2–10.3, 정리 10.2–10.3)
  * CompCert의 핵심 골격과 동일하다. 패스마다 앞으로 시뮬레이션을 모듈식으로 증명해 이어 붙인 뒤 기계 결정성으로 단 한 번에 뒤로 시뮬레이션을 얻는다.
:::
