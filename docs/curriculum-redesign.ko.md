# 교재 교육과정 설계 결정 요약

이 문서는 「Lean 4와 컴파일러 검증」의 확정된 구성(서문 + 0–10장, 세 부, 67개 실습, 63개 용어)과 주요 교육과정 설계 결정을 정리한다. 장별 목차와 시작 경로는 [`curriculum.ko.md`](curriculum.ko.md), 집필 규칙과 장 골격은 [`style.ko.md`](style.ko.md), Verso 원고와 검사 구조는 [`redesign-verso-migration.ko.md`](redesign-verso-migration.ko.md)에 있다.

## 1. 책의 질문과 관통 예제

**책의 질문.** 행렬을 계산하는 식을 고쳐 쓰고 스택 명령으로 옮겨도, 성공하면 같은 행렬을 다음 명령에 넘기고 실패하면 같은 첫 오류를 보고한다는 것을 어떻게 증명할까?

책 전체가 하나의 작은 행렬 언어(Toy JAX)와 하나의 식 $E=T(T(x+⟨B⟩))$를 따라간다.

- **성공 입력 $A$ ($2×3$):** 두 행 $[-2,-1,0]$, $[1,2,3]$에 모든 원소가 1인 $B$ ($2×3$)를 더해 $S=[[-1,0,1],[2,3,4]]$를 얻고, 두 번 전치해 $S$를 돌려준다.
- **실패 입력 $D$ ($3×1$):** 열벡터 $[[2],[1],[0]]$와 $B$ ($2×3$)의 모양이 달라 덧셈에서 순서 있는 모양 오류 $\mathrm{mismatch}(3×1, 2×3)$로 멈춘다.

장마다 새 워크숍이나 새 언어를 만들지 않고, 같은 언어와 같은 두 입력을 값·오류·의미론·재작성·최적화·스택 기계·코드 생성·모양 검사·작은걸음 기계·시뮬레이션의 관점에서 차례로 다시 읽는다.

## 2. 3부 11장 구성과 선수관계

| 부 | 장 | 받는 핵심 결과 | 새로 세우는 핵심 결과 | 다음 장이 쓰는 결과 |
|---|---|---|---|---|
| 준비 | **0장** Lean 4 도구 상자 | 없음(모양 쌍 `Nat × Nat`과 리스트만 사용) | `Shape`, `swapShape_swapShape`, `totalEntries_append` | 1–10장의 기본 정의·증명 전술 |
| 제1부 식의 의미 | **1장** 행렬과 식의 값 | 0장의 정의·등식 전술 | `Matrix`, `transpose`, `Expr`, `value`, `transpose_twice`, `value_trans_trans` | 행렬 법칙 → 4장, 1장 식·값 → 2장 |
| | **2장** 오류가 있는 평가와 왼쪽 우선 | 1장의 행렬·식·값 | `addMatrices`, `EvalError`, `eval`, `eval_embed` | `eval` 네 등식과 첫 오류 순서 → 3–5·7–8장 |
| | **3장** 큰걸음 의미론과 규칙 귀납 | 2장의 `eval`·오류 규칙 | `Evaluates`, `evaluates_iff`, 결정성·전체성, 역전 | 규칙 귀납·`Evaluates` → 4·8·10장 |
| | **4장** 의미 동치와 재작성 규칙 | 1장의 행렬 법칙, 2–3장의 `eval`·규칙 귀납 | `Equiv` (`≈`), `Rewrites`, `Rewrites.sound`, `Ctx`, `Steps` | 의미 동치·합동 → 5장 |
| | **5장** 최적화기의 정확성 | 2장의 `eval`, 4장의 `≈`·`Rewrites` | `walk`, `cancelPair`, `opt`, `opt_equiv`, `NoPair`, `opt_normal` | `opt_equiv` → 7·10장, `opt` → 8장 |
| 제2부 기계로 옮기기 | **6장** 스택 기계와 순차 실행 | 1–2장의 행렬·`addMatrices`·오류, 5장의 최적화 식 | `Instr`, `Stack`, `VMError`, `step`, `run`, `run_append`, `run_append_error` | `run_append` → 7장, `step`·`run` → 9장 |
| | **7장** 코드 생성의 정확성 | 2장의 `eval`, 5장의 `opt_equiv`, 6장의 `run_append` | `compile`, `compile_stack`, `compile_no_underflow`, `optimized_after`, `rightFirst_wrong` | `compile`·`compile_stack` → 8·10장 |
| 제3부 안전성과 시뮬레이션 | **8장** 모양 검사와 안전성 | 2–3장의 `eval`·규칙 대응, 5장의 `opt`, 7장의 `compile_stack` | `shapeOf`, `HasShape`, `Fits`, `hasShape_iff`, `safety`, `complete`, `opt_hasShape`, `compiled_safe` | `HasShape`·`Fits`·`safety`·`opt_hasShape` → 10장 |
| | **9장** 작은걸음 기계 의미론 | 3장의 규칙 대응, 6장의 `step`·`run` | `State`, `MStep`, `MStar`, `Final`, `MStep.deterministic`, `mstep_iff_step`, `run_ok_iff`, `run_error_iff`, `MStar.final_unique` | `State`·`MStep`·`MStar`·`Final`·`MStar.final_unique` → 10장 |
| | **10장** 앞·뒤 시뮬레이션과 정리의 사슬 | 3장의 `Evaluates`, 5장의 `opt_equiv`, 7장의 `compile`, 8장의 `safety`·`opt_hasShape`, 9장의 `MStar`·`final_unique` | `Matches`, `forward`, `backward`, `compiled_progress`, `pipeline` | 책의 종단간 정리 사슬 완성 |

## 3. 핵심 설계 결정

- **0장의 자립성.** 독자에게 Lean 사전 경험을 요구하지 않는다. 0장은 행렬과 `Fin`을 쓰지 않고 모양 쌍(`Nat × Nat`)과 모양 리스트만으로 정의·패턴 매칭·`rfl`·`rw`·`intro`·`apply`·`have`·논리 연결사·`simp`·`omega`·`decide`를 익히게 하며, 이 모양 예제는 8장 모양 검사의 복선이 된다.
- **제3부에서 언어를 바꾸지 않는다.** 8–10장은 1–7장의 `Expr`, `eval`, `Evaluates`, `opt`, `compile`, `step`, `run`을 그대로 사용한다.
  - **모양 검사(8장):** 추론 함수 `shapeOf`와 판단 규칙 `HasShape`를 함께 정의하고 동치(`hasShape_iff`)를 증명해, 3장의 규칙–함수 대응 기법을 정적 분석에 다시 적용한다.
  - **작은걸음 기계(9장):** 갇힌 상태(stuck) 대신 명시적 오류 상태 `State.fail`을 두어, 책 전체의 축인 첫 오류 의미론을 작은걸음 실행까지 유지한다.
  - **시뮬레이션(10장):** 앞으로 시뮬레이션(`forward`)은 후속 코드 `k`와 시작 스택 `s`를 일반화한 채 소스 큰걸음 유도에 대한 귀납으로 증명한다. 뒤로 시뮬레이션(`backward`)은 앞으로 시뮬레이션과 기계의 결정성(`MStar.final_unique`)에서 얻고, 장 끝 「더 나아가기」에서 비결정 명령이 있을 때 이 논증이 깨지는 반례를 보인다.
  - **소스 작은걸음 의미론 제외:** 소스 쪽까지 작은걸음으로 두면 첫 오류 순서를 문맥 규칙으로 다시 증명해야 해 초점이 흐려지므로, 9장 도입에서 이 선택의 이유를 밝히고 기계 쪽 작은걸음에 집중한다.
- **본문과 연습·과제의 역할 분리.** 핵심 정의·정리·증명은 모두 본문에 두고 연습이나 풀이로 미루지 않는다. 총 67개 실습은 손계산·짧은 확인(`★`), 경우 분석 증명(`★★`), 귀납 증명(`★★★`)으로 난이도를 표시하며, 1·2·5–10장의 `CNN-SCALE` 과제는 정수 배율 스칼라곱 $a·e$를 소스에서 시뮬레이션까지 확장하는 연속 줄기를 이룬다.
- **범위 밖(선택 후보).** `let` 바인딩과 공통 부분식 제거(CSE), 행렬 곱셈, 부동소수점, 비용 모델, 레지스터 할당은 본편 범위 밖이며 서문과 10.5절에서 그 경계를 밝힌다.
- **집필 규칙과 용어 통일.** 분량, 두 층(핵심 본문 / 「더 나아가기」), 문체, 접힘 금지, 63개 용어집 기준은 [`style.ko.md`](style.ko.md)에 고정한다.
