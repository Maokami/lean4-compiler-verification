# 《Lean 4와 컴파일러 검증》 v2 커리큘럼 및 검증 아키텍처

이 문서는 *Lean 4 and Compiler Verification* / 《Lean 4와 컴파일러 검증》 v2 개편의 6대 교육·검증 원칙, 3단 길잡이 지도(Level 1–3), 장별 개념 쌍 및 핵심 불변식 체인을 정의한다.

## 1. 핵심 설계 철학: 조용한 오컴파일(Silent Miscompilation)에서 기계 검증 끝판 정리까지

배열·텐서 컴파일러(JAX, StableHLO, XLA 등)에서 가장 위험한 결함은 크래시가 아니라 **조용한 오컴파일(silent miscompilation)** 과 **오류 은폐(error erasure)** 다.

1. 입력 행렬의 형상(shape)을 실행 전에 확인하지 않은 채 `0 · e`를 영행렬 상수로 접거나(`zero_const_not_equiv`), 덧셈의 오른쪽 피연산자를 버리고 왼쪽 피연산자를 복제하면(`dupLeft`), 원래 형상 불일치로 실패해야 할 프로그램이 조용히 잘못된 행렬을 반환한다.
2. 전치 쌍 소거(`T(T(e)) ⟶ e`)를 하향식 단발 패스(`topOnce`)나 무조건 제거(`badDrop`)로 잘못 구현하면, 홀수 개 전치가 어긋나거나 중첩된 전치 쌍이 남는다.
3. 코드 생성기(`compile`)가 피연산자 평가 순서를 오른쪽 우선으로 뒤집으면(`rightFirst_wrong`), 두 하위 식이 서로 다른 형상 오류를 내는 식 `competing = (x + y) + (T(x) + y)`에서 소스 의미론과 다른 오류를 보고한다.
4. 타깃 기계가 비결정적 전이(`FlipStep.keep`, `NdStep.wrongLoad`)를 허용하면, 전방향 시뮬레이션(forward simulation)이 성립하더라도 실제 실행이 소스가 허용하지 않는 엉뚱한 최종 상태에 도달해 역방향 시뮬레이션(backward simulation)이 깨진다.

이 교재는 하나의 일관된 장난감 텐서 언어(**Toy JAX**)와 반복 예제 식 $`E = T(T(x + \langle B \rangle))`을 0장부터 10장까지 끝까지 추적하면서, 위 네 가지 결함을 Lean 4 커널이 기계적으로 배제하는 **끝에서 끝까지 검증된 컴파일러 파이프라인(`pipeline`, Theorem 10.5)** 을 완성한다.

---

## 2. 6대 교육·검증 원칙 (Six Pedagogical & Verification Principles)

1. **원칙 1 — 3단 길잡이 지도 (3-Level Navigation Map)**
   - **Level 1 (표지 및 서문)**: 구체적인 배열 컴파일러 오컴파일 동기, **표 P.1 (검증된 컴파일러 파이프라인 및 의미론 사다리)**, 독자 배경별 **4가지 읽기 경로**(Lean 입문 속성 경로 / 최적화·재작성 엔지니어 경로 / 백엔드·시뮬레이션 엔지니어 경로 / 《프로그래밍 언어》 부록 A 이후 심화 경로), 그리고 **끝판 정리 체인 지도(End-to-End Theorem Chain Map)** 를 제시한다.
   - **Level 2 (부 도입부 — `Part1Intro`, `Part2Intro`, `Part3Intro`)**: 번호 없는 독립 단원(`number := false`)으로 제1부(1–5장: 텐서 식의 의미와 검증된 최적화기), 제2부(6–7장: 스택 기계와 코드 생성), 제3부(8–10장: 정적 형상 안전성, 작은 걸음 기계와 전·역방향 시뮬레이션)의 장 의존성 표, 패스 간 불변식 계약(invariant contract), 증명 기법 대비표를 제공한다.
   - **Level 3 (모든 장 상단 오리엔테이션 — 0장~10장 공통)**:
     1. 통일된 3문단 `:::chapterGuide` (`*In this chapter.*` / `*이 장에서.*`, `*Prerequisites.*` 또는 `*Limit of Chapter N.*` / `*선수 지식.*` 또는 `*N장의 한계.*`, `*Next.*` / `*이어지는 내용.*`),
     2. 조용한 1줄 Lean 모듈·선언·연습문제 메타데이터 줄(`p.lean-meta`),
     3. 4열 핵심 용어 카드 `:::keyTerms` (`Term | Symbol | Meaning | First use` / `용어 | 기호 | 뜻 | 첫 등장`).

2. **원칙 2 — 모든 장의 6단계 서술 구조 (6-Stage Exposition Structure)**
   - **1단계 (손 계산 동기)**: 일반 정의를 내리기 전에 구체 행렬 $`A, B` ($`2 \times 3`), $`D` ($`3 \times 1`), $`S = A + B` 위에서 좌표·형상·스택 변화를 손으로 먼저 계산한다.
   - **2단계 (판단식 해부 & 이중언어 도식 v2)**: 각 장의 핵심 판단식·등식을 번호 붙은 콜아웃 상자(`:::annotatedFormula`)로 분해하고, 순수 Lean 4로 생성한 이중언어 접근성 SVG 도식(`:::figureDiagram`)으로 시각화한다.
   - **3단계 (명시적 증명 전략 — `*Proof strategy.*` / `*증명 전략.*`)**: 주요 정리 증명 직전에 어떤 귀납법(구조 귀납법 vs 규칙 귀납법 vs 리스트 귀납법)을 선택하는지, 그리고 **왜 귀납 가설을 강화해야 하는지**(임의 초기 스택 `s`, 후속 코드 `k`, 정규형 보조 불변식 `NoPair`, 타깃 결정성 `MStar.final_unique`)를 먼저 설명한다.
   - **4단계 (필수 개념 쌍 대비표 — `:::table +header`)**: 매 장(`Ch00`–`Ch10`)마다 학습자가 가장 혼동하기 쉬운 두 개념을 정면으로 비교하는 표를 본문에 둔다.
   - **5단계 (명시적 반례 및 고장 난 컴파일러 분석)**: 전제 하나를 빼거나 패스를 잘못 짰을 때 어떤 구체 텐서 식에서 오컴파일이 일어나는지 Lean 반례 정리로 입증한다.
   - **6단계 (칠판 종합 연습 `::::proofExercise` + 67개 인라인 워크북 실습)**: 각 장 본문의 칠판 종합 문제로 증명 골격을 먼저 점검하고, 67개 Lean 4 실습(`pilot/exercises/**` 및 브라우저 워크북)으로 직접 증명을 완성한다.

3. **원칙 3 — 핵심 불변식과 반례의 본문 내재화 (No Exile to Further Reading)**
   - 귀납 가설 강화 이유, 실패 전파 순서(`competing`), 비결정성이 역방향 시뮬레이션을 깨뜨리는 반례(`FlipStep`), 비종료 명령(`RepeatStep`)이 전체 실행 함수를 막는 이유는 모두 본문 절과 Lean 코드 블록 안에서 직접 증명하며, *더 읽을거리*로 밀어내지 않는다.

4. **원칙 4 — 통일 번호 체계와 용어 단일 진실 공급원 (Unified Numbering & SSOT Glossary)**
   - 모든 장의 정의·보조정리·정리·따름정리는 `Definition N.k`, `Lemma N.k`, `Theorem N.k`, `Corollary N.k` (한국어판 `정의 N.k`, `보조정리 N.k`, `정리 N.k`, `따름정리 N.k`) 단일 수열을 따른다.
   - 영문·국문 대역 용어는 `verso/term-evidence.json`, `Glossary.lean`(`/glossary/`), `Translations/Glossary.lean`(`/ko/glossary/`), 그리고 본문 인라인 용어 팝오버(`term_popovers.py`)가 단일 기준으로 공유한다.

5. **원칙 5 — 영문 정본과 한국어 번역본의 100% 구조·코드 동형성 (100% Lockstep Bilingual Editions)**
   - 영문 원고(`verso/ToyJaxBook/*.lean`)가 정본(canonical manuscript)이며, 한국어 원고(`verso/ToyJaxBook/Translations/*.lean`)는 모든 Lean 코드 블록·기대 출력·절 태그·지시자(`:::chapterGuide`, `:::keyTerms`, `:::annotatedFormula`, `:::figureDiagram`, `::::proofExercise`)가 1:1로 대응한다.
   - `python3 verso/translation.py`와 `python3 tests/chapter_numbers.py`가 해시 정합성과 수치 주장을 자동 검증한다.

6. **원칙 6 — 100% 기계 검증과 신성한 학습자 계약 보존 (Machine-Checked Verification & Sacred Learner Contract)**
   - 본문의 모든 Lean 선언은 `pilot/Chapter00..10/*.lean` 및 `verso/ToyJaxBook/Ch00..10.lean`에서 `sorry` 없이 Lean 4 커널을 통과하며(`propext` 외 추가 공리 없음), `verso/check_learner.py`가 본문 선언과 `pilot` 라이브러리 및 67개 해답의 1:1 일치를 검증한다.
   - `pilot/checks/**`와 `pilot/exercises/**/*.lean`의 학습자 계약 파일 67개는 절대 변경하지 않는다.

---

## 3. 장별 아키텍처 매트릭스 (Preface + Parts 1–3 + Chapters 0–10)

| 단원 | 핵심 질문 | 핵심 판단식 (`:::annotatedFormula`) | 필수 개념 쌍 대비표 | 도식 ID (`:::figureDiagram`) | 핵심 정리 / 반례 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **서문 (`Preface`)** | 왜 배열 컴파일러를 기계로 검증하는가? | 표 P.1 의미론 사다리 & 4가지 읽기 경로 | 테스트/퍼징 vs 기계 점검 증명 | — | 끝판 정리 체인 지도 |
| **0장 (`Ch00`)** | Lean 4에서 값 계산과 보편 증명은 어떻게 다른가? | 전술 목표 상태 `h : P ⊢ Q`와 함수형 타입 판단 | `#eval` 단일 입력 계산 vs `theorem` 모든 입력 증명 | `ch00-eval-vs-proof` | `rfl`, `rw`, `simp`, `omega` |
| **제1부 도입 (`Part1Intro`)** | 텐서 식의 의미와 재작성 최적화를 어떻게 연결하는가? | 제1부 패스 계약: `u ≈ v`와 정규형 `NoPair` | 구문 재작성 vs 의미 동치 보존 | — | 1–5장 의존성 및 귀납법 지도 |
| **1장 (`Ch01`)** | 구문 전치 `T(e)`와 의미 행렬 전치 `τ(m)`은 어떻게 만나는가? | `value ρ (T(e)) = τ(value ρ e)` 및 좌표 교환 `(i,j) ↦ (j,i)` | 구문 식 트리(`Expr`) vs 의미 행렬 값(`Matrix`) | `ch01-syntax-transpose` | `transpose_twice`, 반례 `fakeTranspose` |
| **2장 (`Ch02`)** | 형상 불일치가 있는 식에서 어떤 오류가 먼저 관찰되는가? | 왼쪽 우선 `Except.bind` 전파식 `eval ρ (l + r)` | 전체 평가(`value`) vs 왼쪽 우선 오류 전파(`eval`) | `ch02-left-first-error` | `addMatrices_ok/mismatch`, 반례 `evalRight` on `competing` |
| **3장 (`Ch03`)** | 재귀 평가 함수와 큰 걸음 추론 규칙은 같은 의미를 정의하는가? | 큰 걸음 판단 `ρ ⊢ e ⇓ R`과 8개 생성 규칙 | 재귀 평가 함수(`eval`) vs 귀납적 큰 걸음 관계(`Evaluates`) | `ch03-eval-vs-derivation` | `evaluates_iff`, `evaluates_deterministic`, 역전 보조정리 |
| **4장 (`Ch04`)** | 문맥 속 부분식을 고쳐 써도 값과 첫 오류가 모두 보존되는가? | 문맥 끼워 넣기 합동식 `C[T(T(d))] ⟶ C[d] ⟹ u ≈ v` | 구문 상등(`=`) vs 관찰·의미 동치(`u ≈ v`) | `ch04-context-congruence` | `Rewrites.sound`, `Steps.sound`, 반례 `dupLeft` |
| **5장 (`Ch05`)** | 상향식 순회 한 번으로 모든 인접 전치 쌍을 안전하게 지울 수 있는가? | 국소 법칙 `cancelPair c ≈ T(c)` & 정규형 불변식 `NoPair (opt e)` | 단발 재작성 건전성(`Rewrites.sound`) vs 상향식 정규형(`opt_equiv` + `opt_normal`) | `ch05-bottom-up-opt` | `walk_equiv`, `opt_normal`, 반례 `badDrop`·`topOnce`·`0·e` |
| **제2부 도입 (`Part2Intro`)** | 나무 모양 식을 선형 스택 명령열로 어떻게 낮추는가? | 제2부 스택 접미사 불변식: `run ρ (compile e) s = ok (m :: s)` | 식 트리 재귀 평가 vs 스택 프레임 접미사 보존 | — | 6–7장 계약 및 일반화 전략 |
| **6장 (`Ch06`)** | 선형 명령열을 두 조각으로 쪼개 실행할 때 스택과 오류는 어떻게 이어지는가? | 순차 합성 방정식 `run ρ (p ++ q) s = run ρ p s >>= run ρ q` | 나무 재귀 평가(`eval`) vs 선형 스택 실행(`run`) | `ch06-stack-trace` *(라디오 스테퍼)* | `run_append`, 피연산자 순서 `b :: a :: rest` |
| **7장 (`Ch07`)** | 왜 빈 스택 정리는 귀납법에서 막히고 임의 초기 스택 불변식은 통과하는가? | 코드 생성 계약 `run ρ (compile e) s` & 후속 코드 결합 `optimized_after` | 단독 빈 스택 실행(`[]`) vs 임의 스택 접미사 불변식(`∀ s`) | `ch07-compile-contract` *(라디오 스테퍼)* | `compile_stack`, `optimized_after`, 반례 `rightFirst_wrong` |
| **제3부 도입 (`Part3Intro`)** | 정적 형상 검사, 작은 걸음 기계, 전·역방향 시뮬레이션은 어떻게 하나로 닫히는가? | 제3부 시뮬레이션 정합 관계 `Matches k s R σ` | 정적 보장(`HasShape`) vs 동적 전이(`MStar`) & 전방향 vs 역방향 | — | 8–10장 끝판 정리 조립도 |
| **8장 (`Ch08`)** | 행렬 원소를 읽지 않고 입력 형상만으로 실행 오류 부재를 보장할 수 있는가? | 정적 형상 판단 `Γ ⊢ e : s` + 적합 조건 `Fits Γ ρ` ⟹ 안전성 | 동적 런타임 형상 오류(`EvalError`) vs 정적 형상 검사 보장(`HasShape`) | `ch08-static-shape-safety` | `hasShape_iff`, `safety`, `complete`, `opt_hasShape`, `compiled_safe` |
| **9장 (`Ch09`)** | 명령 한 걸음씩의 전이 관계는 전체 인터프리터 함수와 무엇이 다른가? | 작은 걸음 전이 `⟨i :: c, s⟩ →_ρ σ` 및 반사·추이 폐포 `σ →_ρ^* τ` | 리스트 일괄 실행(`run`) vs 작은 걸음 상태 전이(`MStep` / `MStar`) | `ch09-small-step-chain` | `MStep.deterministic`, `MStar.final_unique`, `run_ok_iff`, 확장 `RepeatStep` |
| **10장 (`Ch10`)** | 전방향 시뮬레이션과 기계 결정성으로부터 역방향 시뮬레이션과 끝판 정리를 어떻게 얻는가? | 시뮬레이션 정합 `Matches k s R σ` 및 끝판 파이프라인 정리 `pipeline` | 전방향 시뮬레이션(`forward`) vs 역방향 시뮬레이션(`backward`) & 모듈형 파이프라인 | `ch10-simulation-pipeline` *(라디오 스테퍼)* | `forward`, `backward`, `compiled_progress`, `pipeline`, 반례 `FlipStep` |
