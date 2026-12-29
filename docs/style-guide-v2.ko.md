# 《Lean 4와 컴파일러 검증》 v2 집필·도식·UI 스타일 가이드

이 문서는 *Lean 4 and Compiler Verification* / 《Lean 4와 컴파일러 검증》 v2의 원고 구성, Verso 커스텀 지시자, 순수 Lean 4 이중언어 SVG 도식 v2, 그리고 3단 반응형 리더 UI 규약을 정리한다.

## 1. 장 상단 3요소 표준 규약 (`Ch00`–`Ch10` 필수)

모든 장(`Ch00.lean`–`Ch10.lean` 및 `Translations/Ch00.lean`–`Ch10.lean`)은 제목 블록(`%%% ... %%%`) 직후에 정확히 아래 순서로 세 요소를 배치한다.

1. **`:::chapterGuide` (3문단 길잡이)**
   - 영문: `*In this chapter.* ...`, `*Prerequisites.* ...` (또는 직전 장의 한계를 짚는 `*Limit of Chapter N.* ...`), `*Next.* ...`
   - 국문: `*이 장에서.* ...`, `*선수 지식.* ...` (또는 `*N장의 한계.* ...`), `*이어지는 내용.* ...`
2. **조용한 1줄 Lean 모듈·실습 메타데이터 (`p.lean-meta`)**
   - `*Lean 4* · ...` 로 시작하는 한 문단으로, 빌드 단계(`polish.py`)에서 자동으로 `<p class="lean-meta">` 스타일이 부여된다.
   - 해당 장의 Lean 소스 링크(`lean/ChNN.html`), 전체 Lean 소스 목록(`lean/index.html`), 핵심 선언 및 실습 개수를 간결하게 안내한다.
3. **`:::keyTerms` (4열 핵심 용어 요약 카드)**
   - 열 머리글 다음에 4~6개의 `term :: symbol :: meaning :: firstUse` 줄을 둔다.
   - 영문 머리글: `Term :: Symbol :: Meaning :: First use`
   - 국문 머리글: `용어 :: 기호 :: 뜻 :: 첫 등장`
   - `Block.keyTerms`는 `<p>` 태그 없이 순수 `<table>` 셀을 렌더링하므로 `korean_site.py`의 영·한 `<p>`/`<pre>` 정렬 불변식을 해치지 않는다.

## 2. 본문 6단계 서술 및 지시자 규약

### 2.1 판단식 해부 상자 (`:::annotatedFormula`)
각 장의 핵심 판단식·전파식·불변식을 한 번은 반드시 `:::annotatedFormula`로 분해한다.
- 첫 줄: 수식 또는 판단식(인라인 코드·KaTeX `$` 포함 가능)
- 둘째 줄 이후: 각 구성 요소(환경, 문맥 구멍, 스택 접미사, 후속 코드, 적합 전제 등)를 번호 배지(①, ②, ③, …)로 풀어서 설명한다.
- `<p>` 태그 대신 `<div class="annotated-formula-eq">`와 `<ol class="annotated-formula-notes"><li>...</li></ol>`로 렌더링되어 영·한 문단 정렬과 독립적으로 동작한다.

### 2.2 명시적 증명 전략 (`*Proof strategy.*` / `*증명 전략.*`)
주요 정리(`Theorem`) 증명(`_Proof._` / `_증명._`)이나 Lean `theorem` 블록에 들어가기 전에 `*Proof strategy.*` / `*증명 전략.*` 단락을 두어 다음 세 가지를 명시한다.
1. **귀납 대상**: 식(`e`)의 구조 귀납법인지, 도출(`h : Evaluates ...`, `h : HasShape ...`)의 규칙 귀납법인지, 명령 리스트(`p : List Instr`)나 전이 사슬(`h : MStar ...`)에 대한 귀납법인지 밝힌다.
2. **일반화(`generalizing`) 변수**: 왜 초기 스택 `s`, 후속 명령열 `k`, 비교 대상 형상 `s₂` 또는 결과 `R₂`를 임의로 열어 두어야 부분식의 귀납 가설이 맞물리는지 구체 분기(예: `add`, `trans`)로 설명한다.
3. **핵심 보조정리·역전(Inversion)**: 어떤 분기가 `cases` 역전으로 닫히고 어떤 분기가 이전 장의 보조정리(`addMatrices_ok`, `run_append`, `MStar.final_unique`)를 소비하는지 짚는다.

### 2.3 필수 개념 쌍 대비표 (`:::table +header`)
모든 장(`Ch00`–`Ch10`)에는 학습자가 혼동하기 쉬운 개념 쌍(예: 구문 vs 의미, 전체 평가 vs 왼쪽 우선 오류 전파, 평가 함수 vs 추론 규칙, 구문 상등 vs 관찰 동치, 단발 재작성 vs 상향식 정규형, 빈 스택 실행 vs 임의 스택 접미사 불변식, 전방향 vs 역방향 시뮬레이션)을 4~5개 기준 축으로 대조하는 `:::table +header` 표를 반드시 포함한다.

### 2.4 칠판 종합 연습 (`::::proofExercise`)
각 장의 연습문제(`# Exercises`) 직전 또는 요약 직전에 `::::proofExercise "제목"` 블록을 두어, Lean 편집기를 열기 전에 종이나 칠판 위에서 핵심 증명 골격·반례·불변식을 스스로 조립해 보게 한다. 해답은 접힌 `<details>` 패널로 제공된다.

## 3. 순수 Lean 4 이중언어 접근성 SVG 도식 v2 (`ToyJaxBook.Diagrams`)

1. **단일 680-단위 좌표계 (`viewBox="0 0 680 H"`)**
   - 본문 폭(`--measure: clamp(48rem, 55vw, 55rem)`) 안에서 확대·축소 없이 또렷하게 읽히도록 가로 폭을 680 단위로 통일한다.
   - `PretendardVariable.woff2`(산세리프 본문·한글)와 `JuliaMono-Regular.woff2` / `JuliaMono-Bold.woff2`(수식·코드·기호)를 `static/fonts/`에 번들링하여 OS와 무관하게 동일한 글리프 폭과 수학 기호(`⊢`, `⇓`, `≈`, `→*`, `⟨c, s⟩`)를 보장한다.
2. **이중언어 자동 전환**
   - `:::figureDiagram "diagram-id"` 내부 캡션에 한글이 포함되면(`hasHangulHtml`), `Block.figureDiagram`이 자동으로 한국어 라벨(`ko = true`)로 SVG와 `aria-label`을 렌더링한다.
   - `translation.py`에서는 영문과 한국어가 동일한 `:::figureDiagram "diagram-id"` 구조 줄을 공유하고 캡션 문단만 번역한다.
3. **3모드 다크 테마 · 인쇄 · 고대비 지원**
   - 모든 색상은 `--dv2-*` CSS 커스텀 프로퍼티 팔레트(slate / blue / teal / amber / coral)를 사용한다.
   - `html[data-textbook-dark]`에서 OS `prefers-color-scheme`과 무관하게 즉시 다크 팔레트로 전환되며, `@media print`와 `@media (forced-colors: active)`에서도 WCAG AA 대비를 유지한다.
4. **무자바스크립트(Zero-JS) CSS 라디오 트레이스 스테퍼 (`traceChoices`)**
   - 6장(`ch06-stack-trace`), 7장(`ch07-compile-contract`), 10장(`ch10-simulation-pipeline`)의 실행·시뮬레이션 도식은 `<fieldset class="diagram-trace">` 라디오 탭을 통해 자바스크립트 없이도 단계별 기계 상태와 증명 단계를 한 걸음씩 넘겨 볼 수 있다. 인쇄·PDF(`@media print`)에서는 모든 단계가 세로로 펼쳐진다.

## 4. 한국어 번역 및 수치·코드 잠금 규약

1. **Lean 블록 무변경 원칙**: `verso/ToyJaxBook/Ch00..10.lean`의 비-`-keep` Lean 블록은 `pilot/Chapter00..10/*.lean`과 `verso/check_learner.py`로 잠겨 있으며, `-keep` 해답 블록은 `pilot/checks/**`와 잠겨 있다. 설명 보강 시 기존 Lean 선언과 기대 출력을 절대 변형하지 않는다.
2. **수치 주장 보존**: `tests/numbers/ch00.py`..`ch10.py`가 검사하는 구체 행렬 원소·형상·스택 깊이·규칙 개수 문장은 한국어 원고에서 정확히 유지하고, 수정 즉시 `python3 tests/chapter_numbers.py`로 확인한다.
3. **해시 스탬프 갱신**: 영·한 원고 쌍(`Preface`, `Part1Intro`–`Part3Intro`, `Ch00`–`Ch10`, `Glossary`, `home.html`)을 수정한 뒤에는 `python3 verso/translation.py --stamp ...`로 원본 SHA-256 헤더를 갱신하고 `python3 verso/translation.py` 전체 검사를 통과시킨다.

## 5. 차세대 3단 리더 UI 및 피드백 규약

1. **단일 기준선 3단 레이아웃**: 좌측 목차 레일, 중앙 본문(`--measure: clamp(48rem, 55vw, 55rem)`), 우측 `.context-lane`(현재 절 목차 + 개인 메모 레일)이 동일한 수직 기준선을 공유하며, 우측 `.context-lane`이 보이는 폭에서는 좌측 목차의 중복 하위 절 펼침을 자동으로 접는다.
2. **단일 피드백 작성기(`composer.ts`) & 공개 Q&A 카드(`reader.ts`)**: 구형 `feedback.js`와 Giscus `discussion.js`를 퇴역시키고, 컴파일러 검증 전용 수식 칩(`ρ ⊢ e ⇓ R`, `u ≈ v`, `run ρ (p ++ q) s`, `Γ ⊢ e : s`, `⟨k, m :: s⟩`), 전송 진행 바, 미전송 3지선다 닫기 보호, 30일 로컬 영수증, 문단 여백 4상태 공개 Q&A 카드로 일원화한다.
3. **격리된 로컬 저장소 키**: `data-book-id="lean4-compiler-verification"`을 기준으로 테마·형광펜·개인 메모·이어 읽기 위치·워크북 초안을 저장하여 다른 교재와 충돌하지 않게 한다.
