# 교재 구성 안내: 서문과 0–10장

이 문서는 공개 사이트와 실습 ZIP에 실린 서문과 0–10장(열한 장, 세 부, 67개 실습, 63개 용어)의 목차, 학습 목표, 주요 정리, 시작 경로를 안내한다. 서문은 책의 질문, 정리의 사슬, 읽는 법, 실습 환경을 한곳에 모은다. 영어 정본은 `verso/ToyJaxBook/ChNN.lean`, 한국어판은 `verso/ToyJaxBook/Translations/ChNN.lean`, 학습자 프로젝트는 `pilot/`이다. 집필 기준은 [`style.ko.md`](style.ko.md), 설계 결정 요약은 [`curriculum-redesign.ko.md`](curriculum-redesign.ko.md), Verso 원고와 검사 구조는 [`redesign-verso-migration.ko.md`](redesign-verso-migration.ko.md)에 있다.

**책의 질문.** 행렬을 계산하는 식을 고쳐 쓰고 스택 명령으로 옮겨도, 성공하면 같은 행렬을 다음 명령에 넘기고 실패하면 같은 첫 오류를 보고한다는 것을 어떻게 증명할까?

책 전체가 한 식 $E=T(T(x+⟨B⟩))$를 따라간다. $x$에 $2×3$ 행렬 $A$를 넣으면 합 $S$를 두 번 전치해 $S$가 나오고, $3×1$ 열벡터 $D$를 넣으면 덧셈이 모양 오류 $(3×1, 2×3)$로 멈춘다. 장마다 이 두 입력을 다시 계산하며 정리의 사슬을 쌓아 올린다.

## 세 부와 준비 장

| 부 | 큰 질문 | 장 |
|---|---|---|
| 준비 | 정의를 쓰고 그 성질을 Lean이 확인하게 하려면 무엇이 필요한가? | 서문 · 0장 |
| 제1부 식의 의미 | 행렬 식은 무엇을 계산하며, 두 식이 같은 결과를 낸다는 것은 무엇이고 최적화기의 정확성은 어떻게 증명하는가? | 1–5장 |
| 제2부 기계로 옮기기 | 나무를 한 줄의 명령으로 옮겨 실행해도 소스가 약속한 값과 첫 오류가 그대로 나온다는 것을 어떻게 증명하는가? | 6–7장 |
| 제3부 안전성과 시뮬레이션 | 실행 전에 오류 없음을 정적으로 보장하고, 작은걸음 기계와 앞·뒤 시뮬레이션으로 정리의 사슬을 어떻게 닫는가? | 8–10장 |

## 장별 목차, 학습 목표, 주요 정리

| 장 | 이끄는 질문 | 학습 목표 | 주요 정의·정리 (Lean 이름) | 실습 수 |
|---|---|---|---|---:|
| **0장** Lean 4 도구 상자: 정의하고 증명하기 | 정의를 쓰고 그 성질을 Lean이 확인하게 하려면 무엇이 필요한가? | 값·함수·구조체·귀납 타입을 정의하고 `#eval`로 확인한다. 등식과 논리 명제를 `rfl`·`rw`·`simp`·`omega`·`decide`와 `intro`·`apply`·`have`·`cases`로 증명한다. | 정의 0.1(`Shape`, `swapShape`, `entries`), 정리 0.2(`swapShape_swapShape`), 정의 0.3(`totalEntries`), 정리 0.4(`totalEntries_append`) | 6 |
| **1장** 행렬과 식의 값 | 컴파일러는 입력을 보기 전에 전치 두 개를 지워도 되는가? | 식(구문)과 값(행렬)을 구별하고 환경에서 값을 계산한다. `Fin` 좌표로 행렬을 정의하고 모든 입력에서 $τ(τ(m))=m$임을 종이와 Lean으로 증명한다. | 정의 1.1(`Matrix`, `shape`, `transpose`), 보조정리 1.2(`transpose_entry`), 정의 1.3(`Expr`, `Env`), 정의 1.4(`value`), 정리 1.5(`transpose_twice`, `value_trans_trans`) | 10 |
| **2장** 오류가 있는 평가와 왼쪽 우선 | 덧셈이 실패하면 어느 오류가 식의 결과인가? | 모양이 다른 덧셈을 첫 오류로 보고하는 `eval`을 정의한다. 왼쪽 우선 평가 순서를 손으로 계산하고, 구조적 귀납으로 1장 식의 값이 보존됨을 증명한다. | 정의 2.1(`sumMatrix`, `addMatrices`), 정의 2.2(`EvalError`, `Result`), 보조정리 2.3(`addMatrices_ok`, `addMatrices_mismatch`), 정의 2.4(`eval`), 정리 2.5(`eval_embed`) | 5 |
| **3장** 큰걸음 의미론과 규칙 귀납 | 평가 규칙은 평가기와 같은 결과를 내는가? | 첫 오류 평가 규칙 여덟 개를 귀납 술어 `Evaluates`로 적고 유도를 그린다. 규칙 귀납과 식 귀납으로 규칙과 `eval`의 동치를 증명하고, 역전·결정성·전체성을 얻는다. | 정의 3.1(`Evaluates`), 정리 3.2(`Evaluates.toEval`), 정리 3.3(`eval_has_derivation`, `evaluates_iff`), 따름정리 3.4(`evaluates_deterministic`, `evaluates_total`), 보조정리 3.5(`trans_error_inv`) | 5 |
| **4장** 의미 동치와 재작성 규칙 | 어떤 재작성이 값과 첫 오류를 모두 지키는가? | 값과 첫 오류까지 같다는 의미 동치를 정의하고 반례로 비동치를 보인다. 쌍 제거 규칙의 건전성을 규칙 귀납으로 증명하고 문맥·합동과 여러 걸음으로 확장한다. | 정의 4.1(`Equiv`, `≈`), 정의 4.2(`Rewrites`), 보조정리 4.3(`trans_trans`), 보조정리 4.4(`congr_*`), 정리 4.5(`Rewrites.sound`), 정의 4.6(`Ctx`, `plug`), 정리 4.7(`rewrites_iff_ctx`, `congr_ctx`), 정의 4.8·따름정리 4.9(`Steps`, `Steps.sound`) | 3 |
| **5장** 최적화기의 정확성: 순회, 보존, 정규형 | 한 번의 순회로 전치 쌍을 모두 지우고도 결과를 지킬 수 있는가? | 국소 규칙을 식 전체에 한 번 적용하는 순회 최적화기 `opt`를 정의한다. 국소 법칙에서 전체 의미 보존을 얻고, 출력에 이웃한 전치 쌍이 없음을 정규형 술어로 증명한다. | 정의 5.1(`walk`, `cancelPair`, `opt`), 보조정리 5.2(`cancelPair_equiv`, `walk_value`), 정리 5.3(`walk_equiv`, `opt_equiv`), 정의 5.4(`notTrans`, `NoPair`), 정리 5.5(`cancel_normal`, `opt_normal`) | 7 |
| **6장** 스택 기계와 순차 실행 | 나무를 한 줄의 명령으로 읽을 때 중간값은 어디에 남는가? | 한 명령의 전이 `step`과 명령열 실행 `run`을 정의하고 손으로 실행한다. 시작 스택을 일반화한 귀납으로 순차 실행 정리와 오류 전파 따름정리를 증명한다. | 정의 6.1(`Instr`, `Stack`, `VMError`, `step`), 정의 6.2(`run`), 정리 6.3(`run_append`), 따름정리 6.4(`run_append_error`) | 7 |
| **7장** 코드 생성의 정확성 | 생성 코드는 뒤에 어떤 코드가 와도 소스의 약속을 지키는가? | 식에서 명령열을 내는 `compile`을 정의하고 임의의 시작 스택에서 정확성을 증명한다. 최적화·순차 실행과 결합해 후속 코드까지 포함한 정리를 얻고, 오른쪽 우선 번역의 반례를 보인다. | 정의 7.1(`compile`), 정리 7.2(`compile_stack`), 따름정리 7.3(`compile_no_underflow`), 정리 7.4(`optimized_after`), 명제 7.5(`rightFirst`, `rightFirst_wrong`) | 8 |
| **8장** 모양 검사와 안전성 | 입력의 모양만 보고 식이 오류 없이 평가된다고 말할 수 있는가? | 정적 모양 추론 함수 `shapeOf`와 판단 규칙 `HasShape`의 동치를 증명한다. 검사를 통과한 식의 안전성·완전성과 최적화가 모양을 보존함을 증명해 생성 코드의 안전성을 얻는다. | 정의 8.1(`Shape`, `ShapeEnv`, `shapeOf`), 정의 8.2(`HasShape`), 정의 8.3(`Fits`), 정리 8.4(`hasShape_iff`), 따름정리 8.5(`hasShape_unique`), 정리 8.6(`safety`), 정리 8.7(`complete`), 따름정리 8.8(`shapeOf_none`), 정리 8.9(`opt_hasShape`), 따름정리 8.10(`compiled_safe`) | 6 |
| **9장** 작은걸음 기계 의미론 | 기계가 명령을 하나씩 수행하는 과정을 따라가면 무엇을 증명할 수 있는가? | 기계 상태 `State`, 한 걸음 관계 `MStep`, 여러 걸음 `MStar`, 최종 상태 `Final`을 정의한다. 결정성과 최종 상태 유일성을 증명하고 6장의 함수 `step`·`run`과 일치함을 보인다. | 정의 9.1(`State`), 정의 9.2(`MStep`), 정의 9.3(`MStar`, `MStar.trans`), 정의 9.4(`Final`), 보조정리 9.5(`final_no_step`), 정리 9.6(`MStep.deterministic`), 정리 9.7(`mstep_iff_step`), 정리 9.8(`run_ok_iff`, `run_error_iff`), 따름정리 9.9(`MStar.final_unique`) | 5 |
| **10장** 앞·뒤 시뮬레이션과 정리의 사슬 | 앞·뒤 시뮬레이션은 소스 유도와 작은걸음 기계 사슬을 어떻게 잇고, 완성된 사슬은 무엇을 보장하는가? | 소스 결과와 기계 상태의 대응 `Matches`를 정의하고 유도 귀납으로 앞으로 시뮬레이션을, 결정성으로 뒤로 시뮬레이션을 증명한다. 모양 검사·최적화·번역·기계를 종단간 정리 하나로 묶는다. | 정의 10.1(`Matches`), 정리 10.2(`forward`), 정리 10.3(`backward`), 따름정리 10.4(`compiled_progress`), 정리 10.5(`pipeline`) | 5 |

- **합계:** 서문 + 11개 장(0–10장), 67개 실습(연습·과제), 영한 용어집 63개 표제어(`verso/ToyJaxBook/Glossary.lean`).
- **장의 공통 구조:** 장 카드 → 도입(동기·질문·받는 결과 표) → 본문 절 → 「더 나아가기」 → 「요약」(정의·정리 표, 새 Lean 구성 요소 표) → 「더 읽을거리」 → 「연습」·「과제」 → 「풀이」.
- **스칼라곱 줄기:** 정수 배율 스칼라곱 $a·e$를 1·2·5·6·7·8·9·10장의 과제(`CNN-SCALE`)로 이어 소스 평가, 최적화, 스택 기계, 코드 생성, 모양 검사, 작은걸음 기계, 시뮬레이션까지 확장한다.

## 시작 경로

저장소 루트에서 elan과 Python 3으로 실행한다. Lean 버전은 `pilot/lean-toolchain`이 고정한다.

| 무엇 | 어디에 |
|---|---|
| 영어 원고(정본) | `verso/ToyJaxBook/Preface.lean`, `verso/ToyJaxBook/Ch00.lean`–`Ch10.lean` (장 순서는 `verso/ToyJaxBook.lean`) |
| 한국어 원고 | `verso/ToyJaxBook/Translations/Preface.lean`, `verso/ToyJaxBook/Translations/Ch00.lean`–`Ch10.lean` (지문 헤더는 `python3 verso/translation.py`로 갱신) |
| 용어집 | `verso/ToyJaxBook/Glossary.lean`, `verso/term-evidence.json` (63개 표제어) |
| 장의 Lean | `pilot/Chapter00.lean`–`Chapter10.lean`이 가져오는 `pilot/ChapterNN/Core.lean` (책 본문의 Lean을 순서대로 모은 파일) |
| 실습 (67개) | ID `CNN-이름`. 시작 파일 `pilot/exercises/NN/CNN-이름.lean`, 검사 `pilot/checks/NN/CNN-이름.lean`, 검사기 `pilot/check_exercise.py` |
| 풀이 | 장 끝 「풀이」 절의 `sol-CNN-이름` |

```sh
cd pilot && lake build                                     # 0–10장의 Lean
lake env lean Chapter00/Core.lean                          # 0장의 예를 실행해 본문의 기대 출력과 대조
cp -n exercises/01/C01-CALC.lean My01Calc.lean            # 시작 파일을 새 이름으로 복사
python3 check_exercise.py C01-CALC My01Calc.lean           # 채우기 전에는 FAIL, 맞으면 PASS
```

장마다 첫 실습은 C00-EVAL, C01-CALC, C02-PROBE, C03-TRACE, C04-CONTEXT, C05-APPLY, C06-OPERANDS, C07-PREDICT, C08-INFER, C09-TRACE, C10-DIAGRAM이고, 나머지 ID는 각 장의 「연습」·「과제」에 있다. 시작 파일 그대로는 검사를 통과하지 못한다. 책을 브라우저에서 읽으려면 `python3 verso/build_site.py --out /tmp/toyjax-site`로 사이트를 만들어 연다.

원고나 Lean을 고친 뒤에는 `sh tools/verify.sh`로 검사한다. 장별 수치(식의 값, 오류 쌍, 스택 변화, 모양, 걸음 수)는 `tests/chapter_numbers.py`가 한국어 원고에서 읽어 `tests/numbers/chNN.py`의 독립 계산과 대조한다. 책 풀이와 학습자 프로젝트의 일치는 `python3 verso/check_learner.py`가 검사한다.
