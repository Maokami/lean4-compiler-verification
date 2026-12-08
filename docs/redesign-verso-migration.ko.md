# 개편판 다섯 장을 Verso 원고로 옮기는 설계 (PM item 154)

기준: `main` ab8e664(개편판 PR #22 병합). 소유자 결정(item 154 e4713)에 따라 `redesign/`의 한국어 원고 다섯 장을 Verso 원고로 옮겨 공개 사이트의 현행판 여섯 장을 교체한다. 이 문서는 무엇이 어디로 가는지, 무엇을 지우는지, 검사가 어떻게 이어지는지를 정한다.

## 1. 결정 요약

| 주제 | 결정 | 근거 |
|---|---|---|
| 정본과 번역 | 영어 `verso/ToyJaxBook/ChNN.lean`을 새로 쓰고 정본으로 둔다. 한국어 `Translations/ChNN.lean`은 개편판 `ko.html`의 문장을 그대로 옮긴다. 두 판의 Lean 블록·기대 출력·수식은 바이트 단위로 같다. | AGENTS.md 「영어 원고가 정본」. 개편판의 한국어 문장은 소유자 검토를 거친 원문이므로 보존한다. 영어는 한국어 문단과 1:1로 맞춰 써서 기존 `translation.py` 대응 검사(문단·목록·제목 수, 코드·수식·수치)를 그대로 쓴다. 개편안이 제안한 '내용 대응 검사'로의 전환은 하지 않는다(별도 결정 사항). |
| 장 수 | 6 → 5. 제1부 식의 의미(1–3장), 제2부 기계로 옮기기(4–5장). | `docs/curriculum-redesign.ko.md` 승인안. `verso/editions.py`의 `PARTS`가 두 부를 표시한다. |
| 장의 구조 | 도입(앞 장의 식으로 던지는 질문 → 이 장이 앞 장의 작은 언어를 어떻게 넓히는지와 장 끝에 할 수 있게 될 일) → 번호 절 N.1…(마지막은 「이 장에서 새로 소개한 Lean 구성 요소」) → 번호 없는 「연습」·「과제」 → 「풀이」. | 소유자 지시(목표를 먼저 밝히고 앞 장의 언어를 넓히는 동기로 도입)와 PL 교재 구조(본문 → 연습 → 풀이). 개편판 도입은 이미 질문과 목표 문장을 갖는다. 목표가 흐린 장만 한 문장을 보탠다. 글머리표 목표 목록은 두지 않는다(개편안). |
| 연습 | 개편판 Exercise·Homework 시트의 문항 하나가 실습 ID 하나(`CNN-NAME`)가 된다. 시작 파일 `pilot/exercises/NN/ID.lean`, 검사 `pilot/checks/NN/ID.lean`, 장 끝 풀이 `sol-ID`. 종이 문항은 본문 문제·풀이 산문으로, Lean 문항은 `sorry`를 채우는 시작 파일로 둔다. | 공개 사이트·실습 ZIP·`check_site.py`·`check_learner.py`·Continuous AI(`tools/review_chapter.py`)가 모두 실습 ID 단위로 동작한다. 시트를 통째로 한 ID로 두면 풀이 블록이 100–240줄이 되고 검토 단위가 너무 커진다. |
| 학습자 프로젝트 | `pilot/Chapter01–05`를 새 장의 Lean으로 다시 만든다. 네임스페이스는 `ChapterNN`(개편판 `RedesignNN`을 개명), 구판 pilot의 공용 선언(`Matrix`, `transpose`, `Expr`, `eval`, `addMatrices` 등)은 개편판이 쓰는 것만 남긴다. `Chapter06`은 지운다. | `check_learner.py`가 책 본문의 선언과 `pilot/ChapterNN`의 선언을 양방향으로 비교한다. 개편판은 pilot을 import해 두 벌이었지만, 공개판에서는 책과 학습자 파일이 같은 선언을 한 벌로 가져야 한다. |
| 본문에 없던 선언 | 개편판 모듈에 있지만 본문 인용이 없던 선언(동반 증명, 스칼라곱 공용 정의, 일부 예)은 본문의 접기(`:::disclosure`)나 「과제」 절의 공용 정의 블록으로 보인다. 아무도 쓰지 않는 것은 지운다. | 학습자 파일의 모든 선언이 책에 보여야 한다(`check_learner.py`). 개편안도 "독자가 코드 창을 닫아도 증명의 빠진 가지가 생기지 않아야 한다"고 정했다. |
| `redesign/` | 이행 PR에서 지운다. `tools/redesign.py`, `tools/redesign_calc.py`, `tests/test_redesign.py`, `tools/verify.sh`의 해당 단계도 지운다. 수치 재계산(`chNN/numbers.py`)만 한국어 원고를 대상으로 옮겨 남긴다(4절). | 이행 뒤 원고·Lean·시트가 두 벌이면 한쪽만 고치는 일이 생긴다. 원문은 git 기록(ab8e664)에 남는다. `verify`의 다섯 검사 중 넷은 Verso 빌드·`check_learner.py`·실습 검사기가 대신한다(4절 표). |
| 옛 6장 URL | 별도 안내 페이지를 만들지 않는다. 게시 뒤 `chapter-06/`은 없다. 옛 판은 병합 전 커밋(ab8e664)의 원고와 실습 ZIP으로 찾는다. | 1–5장 주소도 내용이 바뀌어 옛 문단·실습 앵커(`#C04-LITERAL` 등)는 어차피 사라진다. 6장만 안내해도 옛 링크 전반을 살리지 못한다. 공유 접수 Worker는 `reader-location.json`이 없는 장의 의견을 404로 거절하므로 옛 6장 페이지에서 보낸 의견은 이슈가 되지 않는다. 안내 페이지가 필요하면 소유자가 후속으로 요청한다(6절). |
| 공유 접수 Worker | 이 PR에서 바꾸지 않는다. PL repo `reader-intake/worker.mjs`의 `units: /^0[1-6]$/`는 공개 사이트에 5장판이 게시된 뒤 `0[1-5]`로 좁히는 후속 정리를 권한다. | Worker는 장 번호 검사 뒤 `chapter-NN/reader-location.json`의 리비전과 문단 ID를 확인한다. 6장 파일이 없으면 거절하므로 기능상 변경이 필요 없다. 게시 전에 좁히면 현행판 6장 의견이 막힌다. |
| Continuous AI 회전 | `scripts/automation_common.py`의 `CHAPTERS`를 1–5로. 장 회전은 5주, 실습 회전은 장별 실습 수에 따라 바뀐다. 워크플로 파일(`.github/workflows`)은 건드리지 않는다. | 회전은 `len(CHAPTERS)`와 실습 목록에서 계산된다. 워크플로에는 장 수가 없다(조사함). 워크플로는 item 145 작성자가 고치는 중이다. |
| 템플릿 관리 파일 | 템플릿 v0.4.0 답을 `chapter_count: 5`로 다시 렌더·봉인한다(`.copier-answers.yml`, `.github/book.json`, 교정 양식의 `01–05`, `.github/template-manifest.json`, `template-overrides.json`의 기준 해시). | `check_template_drift.py --strict`가 관리 파일을 manifest와 대조한다. PL #58이 `chapter_count: 9`로 같은 절차를 거쳤다(템플릿 `docs/pull-request-target.ko.md`). |

## 2. 장·절 매핑

### 2.1 장

| 새 장 | 제목(한국어 / 영어) | 개편판 원고 | 구판 대응 | 부 |
|---|---|---|---|---|
| 1 | 행렬 식과 값 / Matrix Expressions and Their Values | `redesign/ch01/ko.html` | 구 1장 + 구 2장의 리터럴·변수·전치 | 제1부 |
| 2 | 첫 오류의 평가 / Evaluation with First Errors | `redesign/ch02/ko.html` | 구 2장 + 평가 규칙·정리 2.2 신설 | 제1부 |
| 3 | 최적화와 의미 동치 / Optimization and Semantic Equivalence | `redesign/ch03/ko.html` | 구 3·4장 통합 | 제1부 |
| 4 | 스택 기계와 명령열 / A Stack Machine and Instruction Sequences | `redesign/ch04/ko.html` | 구 5장 | 제2부 |
| 5 | 코드 생성의 정확성 / Correctness of Code Generation | `redesign/ch05/ko.html` | 구 6장 + 정리 5.2 신설 | 제2부 |

영어 제목은 영어 원고 작성자가 다듬을 수 있다. 장 파일 이름과 주소(`chapter-01`…`chapter-05`)는 그대로다.

### 2.2 절과 태그

`<h2>N.k 제목</h2>` → `# 제목` + `tag := "chNN-sK"`(Verso가 번호를 붙인다). 번호 없는 「앞 장에서 받는 것」(3·5장) → `tag := "chNN-prev"`, `number := false`. `<h3>`(2장 §2.6의 세 소절) → `##` + `tag := "ch02-s6-…"`. 장 끝 세 절은 번호 없이 `chNN-exercises`, `chNN-homework`, `chNN-solutions`.

| 장 | 번호 절 | 정의·정리 번호(그대로 유지) |
|---|---|---|
| 1 | 1.1 행렬과 모양 · 1.2 전치를 손으로 따라가기 · 1.3 식과 환경 · 1.4 식의 값 · 1.5 두 번 전치의 증명 · 1.6 Lean에서 행렬과 첫 증명 · 1.7 더하려면 모양이 맞아야 한다 · 1.8 Lean 구성 요소 | 정의 1.1, 1.2, 정리 1.3 |
| 2 | 2.1–2.9 (2.6에 소절 셋) | 정의 2.1, 정리 2.2, 2.3 |
| 3 | 앞 장에서 받는 것 · 3.1–3.9 | 정의 3.1, 3.2, 3.5, 3.7, 보조정리 3.3, 정리 3.4, 3.6, 3.8 |
| 4 | 4.1–4.7 | 정의 4.1, 4.2, 정리 4.3 |
| 5 | 앞 장에서 받는 것 · 5.1–5.8 | 정의 5.1, 정리 5.2, 5.3 |

### 2.3 원고 요소의 변환

| 개편판 | Verso |
|---|---|
| `<p>`, `<em>`, `<strong>`, `<code>`, `<cite>`, `<a>` | 문단, `_…_`, `*…*`, `` `…` ``, `_…_`, `[…](…)`. 본문의 `[`, `]`, `*`, `_`는 `\`로 이스케이프 |
| `$…$` | `` $`…` `` (KaTeX, 유니코드 기호 그대로. 렌더 확인함) |
| `[[rule 이름 \| 전제 \| 결론]]`, `<div class="rules">` | `` $$`\dfrac{전제}{결론}\;\textsf{이름}` `` 한 블록(중첩 유도 나무도 `\dfrac` 중첩) |
| `<p style="text-align:center">` 계산 사슬 | 표시 수식. 두 판이 바이트로 같아야 하므로 수식 안에는 언어 중립 기호만 둔다(“(정리 4.3)” 같은 산문은 수식 밖으로) |
| `<table>` | `:::table +header` |
| `<pre><code>` 나무 그림 | 언어 없는 코드 블록 |
| `{{조각}}`, `{{decl:경로#이름}}` | 해당 Lean 코드를 그대로 담은 ```` ```lean ```` 블록(네임스페이스만 `RedesignNN`→`ChapterNN`) |
| `{{이름\|stmt}}`(진술만) | 진술과 증명을 모두 싣는다. 긴 증명은 `:::disclosure` 안에 둔다 |
| `<pre class="out">` | 메시지 하나당 ```` ```leanOutput 이름 ```` 하나. 출력을 내는 블록에 `(name := 이름)` |
| `<p class="sheets">` 시트 링크 | 같은 장의 「연습」·「과제」 절 링크 |

### 2.4 Lean 모듈 → 학습자 파일

| 개편판 | 새 위치 | 비고 |
|---|---|---|
| 구 `pilot/Chapter01/Core.lean`·`Start.lean`의 `Matrix`, `transpose`, `shape`, `toRows`, `view`, `sample`, `column`, `transpose_entry`, `transpose_twice` | `pilot/Chapter01/` | 1장 §1.6이 보인다 |
| `Redesign01/{Core,Scale,Examples}` | `pilot/Chapter01/` | `scaleMatrix`, `transpose_scale`은 1장 「과제」의 공용 정의로 보인다 |
| 구 `pilot/Chapter02/Core.lean`(`Expr`, `Env`, `EvalError`, `addMatrices`, `eval`, `inputs`, `Observation`, `observe`, `subexpressions`, `results`) | `pilot/Chapter02/` | 개편판 시트·모듈이 쓰는 것만 남기고 본문이나 접기로 보인다 |
| `Redesign02/{Core,Companion,Earlier,Examples,Scale}` | `pilot/Chapter02/` | Companion의 증명(정리 2.2의 두 방향)은 본문 또는 접기 |
| `Redesign03/{Core,Examples,Companion,Scale}` | `pilot/Chapter03/` | `swalk`·`scancel`·`sopt`는 3장 「과제」의 공용 정의 |
| `Redesign04/{Core,Examples,Scale}` | `pilot/Chapter04/` | `ScaleInstr`·`stepScale`·`runScale`은 4장 「과제」의 공용 정의 |
| `Redesign05/{Core,Examples,Companion}` | `pilot/Chapter05/` | `competing`은 2장의 정의를 쓴다(구 `Chapter06.competing`과 같은 식) |
| 구 `pilot/Chapter01/{First,Addition}.lean`, `Chapter02/Start`, `Chapter03–06/*` | 삭제 | 개편안 「구판 처리」. 설치 확인용 첫 명령은 1장 「연습」 머리의 실습 안내로 옮긴다 |
| `redesign/contracts/*.lean` | 삭제 | 장 사이 선언은 다음 장의 import와 빌드가 검사한다. 2·3장이 같은 이름으로 정의하는 관통 예제는 3장에 숨은 `example … := rfl` 블록으로 같음을 확인한다 |

통합 결과 각 장의 학습자 파일은 `pilot/ChapterNN.lean`(루트)과 `pilot/ChapterNN/Core.lean` 하나다. `Core.lean`은 영어 장이 elaborate하는 블록을 책의 순서대로 담는다(풀이 `-keep`, 실패 예 `+error`, 숨은 블록의 선언은 뺀다). 출력 기준은 `tests/fixtures/lean/chapterNN-core.txt`다. 장 작업 동안은 개편판 모듈을 기계적으로 개명한 판(같은 선언 집합)을 다른 장이 import하는 인터페이스로 썼고, 장마다 `tools/book_preview.py`로 Verso 빌드 없이 블록과 기대 출력을 검사했다.

### 2.5 연습과 과제 → 실습 ID

| 장 | 연습(Exercise 시트) | 과제(Homework 시트) |
|---|---|---|
| 1 | C01-CALC 열의 전치 · C01-PROBE 가짜 전치를 가르는 입력 · C01-GOAL 세 번 전치 · C01-COORD 좌표 하나 읽기 · C01-VALUE 식의 세 번 전치 | C01-SCALE 값의 등식 하나 · C01-SWAP 좌표 하나로 증명하기 · C01-ORDER `T(a·e)`와 `a·T(e)` · C01-HAND 손계산을 Lean으로 · C01-ZERO `0·e`는 상수가 아니다 |
| 2 | C02-PROBE 행과 열을 모두 검사 · C02-TRACE 다른 실패 유도 읽기 · C02-SWAP 오른쪽 우선과 피연산자 교환 | C02-BRANCH 규칙 두 줄과 정리 2.2의 새 가지(시트 과제 1·2) · C02-ZERO 0을 곱하기 전에 · C02-SCALE 전치와 스칼라곱 |
| 3 | C03-APPLY 손으로 적용하기 · C03-CONTEXT 문맥으로 읽기 · C03-PROBE 결함을 드러내는 입력 · C03-SYMMETRY 대칭과 비대칭 | C03-LITERAL 리터럴 접기 · C03-IDEMPOTENT 고정점과 멱등성 · C03-REACH `opt e`는 규칙으로 도달 · C03-WRAP 변수마다 전치 두 개 · C03-SCALE 스칼라곱 |
| 4 | C04-OPERANDS add 직전의 스택 · C04-PREPARE 준비 코드와 뒤 명령 · C04-FAILURE 같은 후속 코드, 두 실패 위치 | C04-SCALE 한 값에서 스칼라곱 · C04-APPEND 정리 4.3 다시 증명 · C04-POSITION 준비 명령의 위치 |
| 5 | C05-PREDICT 세 저장 스택 · C05-RESUME 후속 코드를 잃은 구현 · C05-RIGHT 오른쪽 코드의 시작 · C05-ORDER 덧셈 하나에서 본 `rightFirst` · C05-PLAIN 최적화 없는 정리 5.3 | C05-REJECT 준비 코드 뒤의 소스 오류 · C05-SCALE 스칼라곱의 번역 |

38개(현행 19개). 2장 과제 1(규칙을 두 줄로 적기)은 Lean 부분이 없는 종이 문항이어서 C02-BRANCH에 합쳤다. 구판 ID와 같은 이름(C01-CALC, C01-PROBE, C01-GOAL, C02-PROBE, C02-TRACE, C03-PROBE, C03-WRAP)은 개편안이 그 실습을 옮긴 문항에만 쓴다. 구판 C01-TRANSFER·C04-LITERAL·C05-PROBE·C05-TRANSFER·C06-* 는 개편안대로 새 장의 문항(C03-APPLY의 네 번 전치, C03-LITERAL, C04-OPERANDS, C04-PREPARE, C05-PREDICT·RESUME·REJECT)으로 흡수된다. 구판 워크숍 C01·C02·C03·C04·C05-WORKSHOP은 개편안대로 삭제한다.

각 실습 절에는 문제(종이 부분 포함), 시작 파일을 복사해 검사하는 두 줄 명령, 풀이 링크, 힌트 접기 하나 이상을 둔다(`check_site.py` 요구). 설치·ZIP·PowerShell 안내는 1장 「연습」 머리에 한 번 둔다. 풀이 절에는 종이 부분의 답과 `-keep` Lean 블록 하나를 둔다. 학습자 검사기는 모든 장에 `check_exercise.py`를 쓰고, 1장 전용 `check_chapter01.py`는 지운다.

## 3. 현행판에만 있는 내용의 처리

개편안 「구판 처리」표(`docs/curriculum-redesign.ko.md`)를 그대로 따른다. 이행 시점에 남은 결정만 적는다.

| 현행판 | 처리 |
|---|---|
| 1장 §1 설치와 첫 실행(`First.lean`, `fiveProof`, `0 + n`의 `rfl` 실패 진단) | 1장 「연습」 머리의 실습 안내에 설치·첫 실행 명령만 둔다. `rfl`과 정의상 같음은 개편판 §1.6이 `transpose_twice`로 가르친다. `First.lean`의 수 예와 `+error` 진단은 지운다. |
| 장 머리의 목표 글머리표와 실습 ID 목표 | 삭제(개편안). 목표는 도입 문단이 말한다. |
| 각 장의 「다음 장으로」 | 개편판 각 장의 마지막 본문 절(한계와 다음 장)이 대신한다. |
| 워크숍(시계, 소포, 모빌, 가격표, 좌석, `reject` 외) | `reject`만 C05-REJECT로 남고 나머지는 삭제(개편안). |
| 한국어 서문 `home.html`, 영어 서문 | 새 책의 질문·두 부·다섯 장으로 다시 쓴다(`docs/curriculum.ko.md`의 「책의 질문」). |
| 용어집 | 기존 항목을 유지하고 새 용어(의미 동치, 첫 오류, 평가 규칙·판단, 규칙 귀납, 문맥, 재작성 규칙, 시작 스택, 후속 코드, 스택 부족 등)를 영어 원고의 실제 표기로 더한다. |

## 4. 검사의 이행

| 개편판 `tools/redesign.py verify`의 검사 | 이행 뒤 |
|---|---|
| (1) 장 라이브러리 `lake build` | `cd pilot && lake build`, `cd verso && lake build`(본문 모든 블록 elaborate, 기대 출력 대조) |
| (2) 본문 인용 조각이 실제 Lean 조각으로 풀림 | 본문에 코드가 직접 있으므로 Verso 빌드가 검사한다. `check_learner.py`가 책과 학습자 파일의 선언 일치를 검사한다 |
| (3) `numbers.py` 수치 재계산 | `tests/chapter_numbers.py`가 장별 재계산 모듈(`tests/numbers/chNN.py`, 개편판 `numbers.py`를 옮김)을 한국어 원고에 적용한다. 수치가 영어 원고에도 같은지는 `translation.py`의 수치 대조가 맡는다 |
| (4) 시트: 시작 파일은 `sorry` 경고만, 풀이는 시작 파일을 채운 것이며 허용 공리만 | 시작 파일은 실습 검사기에서 실패해야 하고(새 `tests/lean/check_starters.py`), 책 풀이는 같은 시작 파일 머리로 검사기를 통과해야 한다(`check_learner.py`). 공리는 검사 파일의 `#print axioms`가 본다 |
| (5) 장 사이 계약 | 다음 장 블록이 앞 장 선언을 쓰므로 빌드가 검사한다 |
| `pack`(PDF·글꼴 내장) | 삭제. 공개 사이트가 읽기용 판이다 |

`tests/lean/check_chapterNN_release.py`(장별 오답 시나리오)는 새 실습에 맞춰 다시 쓴다. 공통 검사(시작 파일 실패, 풀이 통과, 관련 없는 초안 파일 무시)를 한 파일로 두고, 장별 오답 사례는 개편판 시트가 명시한 함정(가짜 전치, 한 축만 검사, 후속 코드 버림 등)만 둔다.

## 5. 작업 나누기

| 단계 | 담당 | 파일 경계 |
|---|---|---|
| 0. 인터페이스용 pilot 이식, 변환기·미리보기 도구 | 총괄(Opus) | `pilot/Chapter0*`, `tools/book_preview.py` |
| 1. 장별 한국어 원고 정리 + 영어 정본 집필 + 실습 | 장마다 Opus 하위 에이전트 하나, 다섯이 병렬 | 장 N: `verso/ToyJaxBook/ChNN.lean`, `Translations/ChNN.lean`, `pilot/exercises/NN/`, `pilot/checks/NN/`. Verso·pilot의 `lake build`는 하지 않고 `tools/book_preview.py`·`check_exercise.py`·`translation.py --check N`으로 검사 |
| 1'. 장 수·템플릿·테스트·문서 경로 정리, `redesign/` 삭제 | Sonnet 하위 에이전트 하나 | `verso/*.py`, `scripts/`, `tools/`(release·review·verify), `tests/`, `.copier-answers.yml`, `.github/book.json`·교정 양식·manifest, `template-overrides.json`, `docs/`의 운영 문서 |
| 2. 통합: Verso 빌드(1→5장 순서), `pilot/ChapterNN` 재생성, 서문·용어집, 전체 검사 | 총괄 | 공용 파일 |
| 3. 독립 리뷰 1회 + 수정 확인 1회 | 작성에 참여하지 않은 Opus 하위 에이전트 | 읽기 전용 |

## 6. 소유자에게 남는 결정

1. 옛 6장 주소 안내 페이지를 둘지(기본: 두지 않음).
2. 공유 접수 Worker의 장 범위를 `0[1-5]`로 좁히는 PL repo 후속 PR(기본: 공개 게시 뒤 별도 처리).
3. 개편안이 제안한 '문단 대응 → 내용 대응' 번역 검사 전환(기본: 이번에는 하지 않음. 영어를 한국어 문단에 맞춰 써서 기존 검사를 유지).
