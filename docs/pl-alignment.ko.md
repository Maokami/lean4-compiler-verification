# PL 교재 대조와 개선 목록

기준: PL 교재 `Maokami/programming-languages` 로컬 `f3edbf0`(#109)와 원격 기본 브랜치의 #110·#111, 이 교재 `main` `c0def11`(#7). 2026-12-07 작성. PL 전체 인벤토리는 Opus 검토 보고를 리드가 판단해 줄였다. 판단은 **그대로**(구조와 동작을 옮긴다), **맞춤**(구조를 따르되 경로·규모·정책을 바꾼다), **보류**(이 PR 범위 밖, 다음 단계), **제외**(이 교재에 맞지 않는 구체적 이유가 있다)로 적는다.

## 1. 원고와 빌드

| PL 구성 | PL 위치 | 이 교재 | 판단과 이유 |
|---|---|---|---|
| Verso 원고, Manual genre, 루트 문서의 `{include 1 …}` | `verso/PLBook.lean`, `PLBook/ChNN.lean` | `verso/ToyJaxBook.lean`, `ToyJaxBook/ChNN.lean` | 그대로. 기존 HTML 조각(`book/chapters`, `book/hints`, `book/solutions`)과 `{{인용 키}}` 치환을 없앤다. |
| Lean 고정과 Verso 태그 | `verso/lean-toolchain`, `lakefile.toml`(`verso` `v4.35.0`) | Lean 4.36.0, `verso` `v4.36.0` | 맞춤. 학습자 프로젝트가 이미 4.36.0이라 한 버전으로 맞춘다. 4.36은 `lean --run`에서 MD4Lean 네이티브 심볼을 찾지 못해 `lake exe textbook`으로 렌더한다. |
| 장 안 Lean 코드의 실제 elaboration | `PLBook/Ch33.lean`, `Ko/ChNN.lean`의 ```` ```lean ```` | 모든 정의·예·`#eval`·오류 예를 ```` ```lean ```` 블록으로 둔다 | 맞춤. PL은 증명을 주로 수식으로 쓰고 Lean은 별도 모듈에 둔다. 이 교재는 Lean이 본문이므로 본문 블록 자체를 elaborate한다. 기대 출력은 `leanOutput`으로, 실패 예는 `+error`와 진단 비교로 빌드에서 검사한다(기존 `tests/fixtures/lean`과 `#guard_msgs` 역할). |
| 별도 실습 저장소와 편집기 | `static/workbook.js`, `pl-semantics-labs` | `pilot/` 학습자 프로젝트 유지 | 맞춤. 독자가 Verso 없이 가볍게 빌드하도록 `pilot/`을 남긴다. `verso/check_learner.py`가 본문 선언과 `pilot/ChapterNN/*.lean` 선언이 같은지, 실습 ID·시작 파일·검사 파일·풀이가 대응하는지 검사한다. 브라우저 편집기는 보류(아래 4절). |
| 장 끝 4절(연습·풀이·세미나·출처)과 `study.py` 접힘 | `study.py`, `check_study.py` | 본문 흐름 속 실습 절 + 단계별 힌트 disclosure + 장 끝 `풀이` 절 | 맞춤. 실습이 각 절의 개념 직후에 나와야 하는 실습서다. 힌트는 PL `Disclosure` 확장(`:::disclosure`)을 그대로 쓰고, 풀이는 장 끝 번호 없는 절에 모아 PL처럼 접힌 `chapter-appendix`로 보인다(링크가 가리키면 `reader.js`가 연다). 세미나 절은 제외(정기 세미나 없음). |
| 풀이 검사 | PL에는 연습 풀이 자동 검사가 없음 | 풀이 블록은 `-keep`으로 본문 환경을 오염시키지 않고 elaborate, 같은 코드를 시작 파일 머리말과 합쳐 `pilot/check_exercise.py`로 다시 판정 | 이 교재 고유 강화. 기존 `book/answers/*.lean`을 원고 안으로 옮겨 정답이 한 곳에만 있다. |
| 한국어판: 동기화 번역과 지문 헤더 | `PLBook/Translations/ChNN.lean`, `translation.py` | `ToyJaxBook/Translations/ChNN.lean`, `verso/translation.py` | 그대로. 첫 두 줄 `-- English SHA-256`, `-- Terminology SHA-256`이 현재 영어 원고·용어와 맞을 때만 한국어 장을 게시하고, 맞지 않으면 “번역 갱신 대기” 페이지와 같은 위치의 영어 원문으로 안내한다. |
| 번역 대응 검사 `check_pair` | `translation.py` | 같음 | 맞춤. 문단·목록·제목 단위 수, 코드·수식·링크 목적지, Verso 구조 줄, 번호, 용어집 금지어·필수어를 비교한다. Lean 블록과 출력은 바이트 단위로 같아야 한다. 한국어 장의 `import ToyJaxBook.ChNN`은 `ToyJaxBook.Translations.ChNN`으로만 바뀔 수 있다(두 판이 같은 이름의 Lean 선언을 각자 elaborate하므로). |
| 이전 판 한국어 원고 아카이브 | `PLBook/Ko`, `MainKo.lean`, `check_translation.py` | 없음 | 제외. PL의 v1.1 이전 판 보존용이다. 이 교재에는 보존할 이전 Verso 판이 없다. |
| 용어집과 용어 근거 | `PLBook/Glossary.lean`, `term-evidence.json` | `ToyJaxBook/Glossary.lean`, `verso/term-evidence.json` | 맞춤. 기존 한영 원고에서 쓰인 대응어(증명 항, 목표, 정의적으로 같다, 식 나무, 환경, 모양 불일치, 스택 기계 등)를 표로 고정하고 금지 변형을 검사한다. “검사 표시” 범주는 이 교재의 정리가 모두 Lean으로 검사되므로 한 줄 설명으로 줄인다. |
| 차례·탐색 UI | `editions.py`, `korean_site.py`, `static/reader.*`, `korean-search.js` | 같은 파일명으로 이식 | 맞춤. 11장(0–10장)이고 부 구분 셋(1–5장, 6–7장, 8–10장). 현재 장의 절 차례를 전체 장 목록보다 먼저(PL #58), 한국어판 머리글·이전/다음 버튼 번역, 언어 전환 시 같은 문단 유지, 한국어 본문 검색(#57), 모바일 확대 허용, 번역 상태 배지. |
| 문단 주소 | `passages.py` | 같음 | 그대로. 의견과 정정 기록이 가리킬 안정된 문단 ID. |
| 정정 기록 렌더 | `review_index.py`, `feedback/reviews/*.json` | 아직 없음 | 보류. 기록이 0건(`feedback/reviews/.gitkeep`)이라 지금 렌더할 것이 없다. 독자 의견 봇 PR은 빌더(`verso/*.py`)를 고칠 수 없으므로, 첫 정정 기록이 병합되기 전에 사람이 PL `verso/review_index.py`와 문단 별칭을 이식하는 후속 PR을 연다(조건: `feedback/reviews/`에 첫 JSON이 생기는 독자 의견 PR). |
| 빌드 스크립트 | `build_site.py`(임시 디렉터리에서 생성 후 교체, `release.json`·`book-source-commit` 메타) | `verso/build_site.py` | 그대로. 실습 ZIP과 실습 파일 목록 페이지를 이 교재용으로 추가한다. |
| 인쇄본 | `print_book.py` | 없음 | 보류(P2). 오프라인 독자가 생기면 추가한다. |
| 슬라이드 | `static/slides` | 없음 | 제외. 발표 회차가 없다. |

## 2. 독자 의견

| PL 구성 | PL 위치 | 판단과 이유 |
|---|---|---|
| 문단 선택·인용·정정 작성 창 | `static/composer.js`, `.css` | 맞춤. 장 끝 「Questions and feedback/질문과 의견」 영역은 PL `study.py`와 같은 마크업·배치(질문하기·정정 제안·문단 선택)이고, giscus 토론과 Lean 브라우저 실습은 넣지 않는다. 질문도 같은 초안·접수 경로로 보낸다(`mode: question`). 기존 `tools/feedback.py`·`feedback.js`(본문 복사 → GitHub 정정 양식)를 composer 방식으로 바꾸되, 원본 저장소가 private이므로 정정 경로는 저장소 접근 권한이 있는 독자용으로 유지한다. 공개 독자 경로는 소유자 결정(5절). |
| 장 Q&A·giscus·질문 피드 | `static/study.js`, `study-threads.json` | 반영(PM item 145, 저장소 공개 전환 뒤). `verso/static/discussion.js`가 「질문과 의견」 안의 「독자 질문과 토론」을 열 때 Q&A Discussions에서 이 장의 질문을 비인증 REST API로 읽고, General 범주의 giscus 장 토론(`Chapter NN · 영어 제목`, 두 판 공유)을 불러온다. 정정 기록 피드와 페이지 안 질문 보기(`?question=N`)는 가져오지 않았다. 이전 판단: 원본 저장소가 private이라 제외. |
| Issue 양식 라벨 | `.github/ISSUE_TEMPLATE/correction.md`(`labels: textbook feedback`) | 반영(템플릿 v0.3.0 verso-translated, PM item 145). 양식이 `textbook feedback` 라벨과 장 번호 칸, 기여 조건을 갖는다. 이전 판단: 보류. 템플릿 관리 파일이라 여기서 고치면 `check_template_drift.py --strict`가 실패한다. 공통 템플릿에 라벨을 넣거나 승인된 예외(`template-overrides.json`)로 등록할 때까지 private 양식으로 연 정정은 관리자가 `textbook feedback` 라벨을 붙여야 자동 검토가 시작된다. 제목 접두사 대체 수집은 하지 않는다(라벨 없는 Issue로 유료 검토가 시작되지 않게). 공개 사이트 접수 Worker는 라벨을 붙여 만든다. |
| 사이트 접수 Worker | 원격 `reader-intake/`(#111) | 맞춤(B). 소유자 결정으로 도입한다. 공개 사이트 독자가 GitHub 로그인 없이 라벨 Issue를 남긴다. Cloudflare 계정·Turnstile 키·Issues 전용 App 생성과 비밀값 등록은 소유자 단계다. |

## 3. CI·배포·저장소 규칙

| PL 구성 | 판단과 이유 |
|---|---|
| 필수 검사 이름 `Textbook verification` | 그대로. `book.yml`의 검증 job 이름을 고정해 봇 PR의 commit status와 같은 context를 쓴다. 보호 브랜치 지정은 저장소 설정이므로 소유자 승인 후. |
| CODEOWNERS로 번역 승인 | 반영(템플릿 v0.3.0, PM item 145). `/verso/ToyJaxBook/Translations/Ch*.lean`과 `/.github/CODEOWNERS`를 소유자가 승인한다. 브랜치 보호의 code owner 리뷰는 저장소 설정이다. |
| Pages 게시 후 서빙 SHA 확인(#106) | 이미 있음. 이 교재는 PL처럼 이 저장소의 Pages에 `actions/deploy-pages`로 게시하고(2026-12까지는 private 원본에서 별도 공개 사본 저장소로 push) `tools/public_pages.py smoke`로 `release.json`을 확인한다. Verso 출력으로 대상만 바꾼다. |
| `template-drift.yml` | 반영(PM item 145). PL·DT와 같은 `template-drift.yml`을 두고, `tools/verify.sh`도 계속 `check_template_drift.py --strict`를 실행해 필수 검사 `Textbook verification` 안에서 어긋남을 막는다. |
| AGENTS.md 협업 규칙 | 맞춤(B). 영어 정본 우선, 로컬 검사/CI/병합/게시를 구분해 보고, 병합 전에는 기능을 활성이라 말하지 않는다. |
| `docs/curriculum` 장별 목표 문서 | 맞춤. 각 장 첫머리의 `목표` 목록이 기준이 되고, AI 장 검토가 이를 읽는다. |

## 4. Continuous AI

PL의 AI 워크플로는 모두 gh-aw v1.2.2 Markdown 워크플로다. 신뢰된 Python 수집 단계 → 읽기 전용 Claude → 위협 검사(Haiku) → 허용 경로·크기를 검사하는 쓰기 단계로 나뉘고, 실행당 USD 한도·턴·시간, gh-aw 일일 크레딧, `review_capacity.py`의 일일 자동 실행 상한으로 비용을 네 겹으로 묶는다. 중복은 입력 지문(SHA-256)을 Markdown 링크 fragment로 남겨 막는다(gh-aw가 HTML 주석을 지우므로, #29·#30·#97).

| PL 워크플로 | 이 교재 | 판단과 이유 |
|---|---|---|
| (없음) | `chapter-review.md` 능동 장 검토 | 이 교재 고유(P0). 독자가 적고 정확성이 핵심이라 독자 의견을 기다리지 않고 장을 순회 검토한다. 영·한 진술, 본문 주장과 Lean 선언, 실습 문장과 `pilot/checks`의 요구를 대조해 지문 붙은 Issue로 남긴다. AI는 `pilot/checks/**`와 실습 `.lean`을 고칠 수 없다. |
| 로컬 Qwen 장 검토 `maintenance.yml` | 유지·수정 | 맞춤(P0). API 비용 없는 결정적 검사 lane으로 남기고 원본 경로를 Verso 원고로 바꾼다. 예약 누락(아래 6절)에 대비해 같은 주 보조 슬롯과 `chapter=auto` 수동 실행을 넣는다. |
| `reader-feedback.md` + `reader-feedback-followup.yml` | 이식 | 맞춤(P1). 허용 파일은 영·한 장, Glossary, `feedback/reviews/*.json`. 봇 PR에도 `Textbook verification` status를 붙인다(#14·#64·#76). |
| `korean-translation.md` + 대기열 | 이식 | 맞춤(P1). 지문이 낡은 장부터 한 장씩 draft PR. 소유자가 닫은 같은 지문은 재제안하지 않고 `translation: retry` 라벨로만 재요청(#97). 자동 병합은 보류(P2). |
| `pr-revision.md`(`/revise`) | 이식 | 그대로(P1). |
| `maintenance-triage.md` + 비AI 현황 댓글 + 게시 검증 | 이식 | 맞춤. 비AI 현황(P0)에 장별 번역 상태와 예약 실행 여부를 넣는다. AI triage는 PL 비용의 78%였으므로(#101) 사람의 Issue·PR 사건만 트리거로 두고 하루 4회로 제한한다. |
| `review_capacity.py` | 이식 | 그대로(P0). `TEXTBOOK_AI_MODE`, 키 없음, 24시간 실패 보류, 일일 자동 상한. |
| `check_workflow_locks.py`, `actions-lock.json` | 이식 | 그대로(P0). |
| 보정기 `automation_reconcile.py` | 최소판 | 맞춤(P1). 게시 누락과 주간 예약 누락만 먼저. |
| `seminar-brief.md` | 없음 | 제외. 세미나 일정과 Discussions가 없다. |
| `reader-correction.md` | 없음 | 제외. 답변 초안만 만드는 수동 도구로, `reader-feedback`과 `pr-revision`이 같은 역할을 한다. |
| `publish-chapter01-feedback.yml`, Sites 동기화 | 없음 | 제외. PL의 저장소 이전·외부 사본에만 있던 일회성 경로다. |

## 5. 이 밖의 개선 목록과 우선순위

| 우선 | 개선 | 적용 |
|---|---|---|
| P0 | **장 목표를 먼저 밝힌다.** 각 장 첫머리에 이 장에서 할 수 있게 될 일을 3–4개로 적고, 2장부터는 앞 장의 작은 언어로 할 수 없던 일을 보여 준 뒤 이번 장의 확장(식 나무 → 변환 → 증명 → 스택 기계 → 컴파일러 정확성)으로 들어간다. | 이 PR(A) |
| P0 | **풀이·출력·실패 예를 빌드가 검사한다.** `leanOutput`, `+error`, `-keep` 풀이와 `check_learner.py`. | 이 PR(A) |
| P0 | **번역 대응 검사와 용어집.** 기존에는 코드 블록과 인용 키만 비교했다. 문단 단위 대응·번호·링크·용어를 검사한다. | 이 PR(A) |
| P0 | **탐색 UI.** 장 차례, 이전/다음, 절 차례 우선, 언어 전환, 한국어 검색, 힌트 접힘, 풀이로 가는 링크. | 이 PR(A) |
| P0 | **Continuous AI 기반과 예약 신뢰성.** `review_capacity.py`, 상태판, 장 검토, lock 검사, `maintenance.yml` 보조 슬롯. | 스택 PR(B) |
| P1 | 독자 의견·번역·`/revise` 워크플로, GitHub App, 보정기. | 스택 PR(B), 비밀값은 소유자 |
| P1 | 실습 중 `live.lean-lang.org`에서 단독 실행되는 워크숍(C01·C02·C04 WORKSHOP)에 “브라우저에서 열기” 링크. | 보류. 외부 편집기의 Lean 버전 고정 확인이 필요하다. |
| P2 | 인쇄본, 번역 자동 병합, 사이트 접수 Worker, Discussions. | 접수 Worker와 Discussions는 반영. 나머지 보류 |

## 6. `maintenance.yml` 예약 미실행

2026-12-07 07:01 UTC 조회 기준으로 워크플로는 `active`, 12-05 `main` 반영, Actions 활성, `TOY_JAX_WEEKLY=true`였고 schedule run은 0건이었다. 변수 관문이 막았다면 skipped run이 남으므로 관문 문제가 아니다. 같은 계정 PL 저장소의 같은 분(`17 1`) cron도 최근 7.5–21시간 늦거나 누락됐고, 이 저장소의 `pages-audit`(04:17)도 실행되지 않았다. GitHub 스케줄러 지연·누락으로 판단한다. 설계상 결함은 수동 실행이 주차 회전을 따르지 않아 누락된 주를 같은 규칙으로 다시 돌릴 수 없다는 점이다. 수정은 스택 PR(B)에 둔다: 같은 주 보조 슬롯, `chapter=auto` 수동 실행, 현황판의 예약 누락 표시.

## 7. 소유자 결정(2026-12-07, PM item 131)

1. 옛 공개 주소(`chapter01-ko.html`, `hints01-en.html`, `solutions01-en.html`, `index-ko.html`, `practice-ko.html` 등)는 버린다. 리디렉트 페이지를 만들지 않고 README·문서의 링크만 새 경로로 고친다.
2. Continuous AI는 PL과 같은 이름의 키와 구성을 쓴다. 저장소 변수 `GH_AW_DEFAULT_MAX_DAILY_AI_CREDITS=300`, 라벨 4종(`textbook feedback`, `reader proposal`, `chapter review`, `translation: retry`), 상태판 Issue #8을 만들었다. `ANTHROPIC_API_KEY`와 전용 App(`TEXTBOOK_APP_CLIENT_ID` 변수, `TEXTBOOK_APP_PRIVATE_KEY` 비밀값)은 소유자가 등록한다. `Textbook verification` 필수 검사는 병합 후 main에서 한 번 성공한 뒤 지정한다.
3. 공개판 독자 의견은 PL #111처럼 사이트 접수 Worker로 받는다(B).
