# Verso 원고와 검사 구조 설계 요약

이 문서는 「Lean 4와 컴파일러 검증」의 Verso 원고, 학습자 프로젝트(`pilot/`), 빌드·번역·수치·실습 검사, 자동화 회전의 확정된 기술 설계를 요약한다. 빌드와 운영 명령의 자세한 사용법은 [`../verso/README.md`](../verso/README.md)와 [`contributing.md`](contributing.md)에 있다.

## 1. 핵심 구조 결정

| 주제 | 확정 구조 | 근거 |
|---|---|---|
| 영어 정본과 한국어판 | 영어 `verso/ToyJaxBook/Ch00.lean`–`Ch10.lean`과 `Preface.lean`이 정본이고, 한국어 `verso/ToyJaxBook/Translations/`가 그 대응 번역이다. 두 판의 문단·목록·제목 단위 수, 수식, Lean 블록과 `leanOutput`은 1:1로 일치한다. | `verso/translation.py`가 첫 두 줄 지문 헤더(`-- English SHA-256`, `-- Terminology SHA-256`)와 대응 검사를 자동으로 검증한다. 지문이 맞지 않는 장은 한국어판에서 영어 원문으로 안내하는 대기 페이지가 된다. |
| 장 번호와 부 | 서문과 0장은 번호 없는 장(`number := false`, 0장은 제목에 직접 번호 표기)이고, 1–10장은 세 부(제1부 1–5장, 제2부 6–7장, 제3부 8–10장)로 나뉜다. | 장 목록 `CHAPTERS = range(0, 11)`을 `verso/book_lean.py` 한 곳에 정의하고 `editions.py`, `check_site.py`, `tests/`가 공유한다. |
| 태그와 앵커 보존 | 절 태그는 장 번호에 묶이지 않는 의미 이름(예: `evaluation-rules`, `opt-traversal`)을 쓴다. 실습 태그는 `CNN-NAME`, 풀이 태그는 `sol-CNN-NAME`, 장 경로는 `chapter-NN/index.html`이다. | 장 번호 변경에도 링크가 깨지지 않는다. 과거 앵커는 `verso/moved-anchors.json`과 페이지 스크립트로 현재 위치에 투명하게 연결한다. |
| 본문 Lean과 학습자 거울 | 각 장의 공개 Lean 블록은 `verso/ToyJaxBook/Core/ChNN.lean` 및 `pilot/ChapterNN/Core.lean`과 선언이 1:1로 대응한다(`pilot/ChapterNN.lean`이 가져옴). | `verso/check_learner.py`가 책 본문 선언과 학습자 모듈 선언의 양방향 일치를 검사한다. 독자는 Verso 없이 `pilot/`만 가볍게 빌드한다. |
| 실습 67개와 검사기 | 모든 문항은 실습 ID(`CNN-NAME`) 하나로 식별하며, 시작 파일 `pilot/exercises/NN/ID.lean`, 검사 파일 `pilot/checks/NN/ID.lean`, 장 끝 풀이 `sol-ID`(```` ```lean -keep ```` 블록)를 둔다. 공통 검사기는 `pilot/check_exercise.py`다. | `tests/lean/check_starters.py`는 모든 시작 파일의 FAIL을, `verso/check_learner.py`는 책 풀이를 채운 답안의 PASS를, `pilot/checks`의 `#print axioms`는 허용 공리만 썼는지를 확인한다. |
| 브라우저 실습 | 각 문항의 복사·확인 명령 아래에 템플릿 v0.7.1 실습 화면(`verso/workbooks.py`, `verso/workbooks.json`)을 붙인다. | 운영 Playground(`Chapter00`–`Chapter10`)와 단독 실행용 `CNN-X.standalone.lean`(0장부터 해당 장까지 `Core.lean` 결합)을 함께 제공하며, `tests/lean/check_workbooks.py`가 단독 시작 코드를 검사한다. |
| 템플릿 관리 | `textbook-template` v0.7.1(`verso-translated` 프로필, `chapter_count: 10`, `chapter_zero: true`)을 기준으로 `.github/template-manifest.json`과 `template-overrides.json`을 유지한다. | `python3 .github/check_template_drift.py --strict`가 로컬 검증과 CI(`Template drift`)에서 드리프트를 막는다. |
| Continuous AI 회전 | `scripts/automation_common.py`와 `tools/review_chapter.py`의 `CHAPTERS`는 `00`–`10`(11개 장)이다. | Claude 장 검토(`chapter-review.md`)와 로컬 Qwen 실습 검토(`maintenance.yml`)가 0–10장 전체와 67개 실습을 순회하며, 두 lane은 `ROTATION_OFFSET = 3`으로 같은 주에 겹치지 않게 둔다. |

## 2. 원고 표기 규약

- **수식:** 인라인 `` $`…` ``와 별행 `` $$`…` ``(KaTeX). 두 언어판이 바이트 단위로 같아야 하므로 수식 안에는 언어 중립 기호만 두고 산문 설명은 수식 밖에 적는다.
- **추론 규칙과 유도 나무:** 별행 수식의 `\dfrac{전제}{결론}\;\textsf{이름}` 형식을 쓴다.
- **Lean 블록과 기대 출력:** 본문 블록은 Verso 빌드가 직접 elaborate한다. 출력이 있는 블록에는 `(name := 이름)`과 ```` ```leanOutput 이름 ````, 의도적 실패 예에는 `+error`, 풀이 블록에는 본문 환경을 오염시키지 않는 `-keep` 옵션을 쓴다.
- **접힘과 풀이:** 본문, 힌트, 풀이 절 모두 접지 않는다. 각 문항은 문제 → 복사·확인 명령 → 한 줄 힌트 → `풀이 ↓` 링크 순서를 따르며, 풀이는 장 끝 「풀이」 절에 모은다.

## 3. 자동 검증 체계 (`sh tools/verify.sh`)

1. **정적·번역·수치 검사:** 템플릿 드리프트(`check_template_drift.py --strict`), `verso/tests`, `verso/static/*.js` 문법, gh-aw 워크플로 lock 일치(`scripts/check_workflow_locks.py`), 번역 지문·대응(`verso/translation.py`), 0–10장 수치 독립 재계산(`tests/chapter_numbers.py` + `tests/numbers/ch00.py`–`ch10.py`).
2. **학습자 프로젝트 검사:** `pilot/` 전체 `lake build`, `Chapter00`–`Chapter10` 기대 출력(`tests/fixtures/lean/chapterNN-core.txt`) 및 공리 검사(`tests/lean/check_pilot.py`), 시작 파일 FAIL·오답 시나리오 검사(`tests/lean/check_submissions.py`, `tests/lean/check_starters.py`, `tests/lean/check_wrong_answers.py`).
3. **Verso 빌드와 사이트 검사:** `verso/` 전체 `lake build`와 `Core.Ch00`–`Ch10`, 책·학습자 일치 및 풀이 PASS 검사(`verso/check_learner.py`), 공개판 빌드(`tools/release_site.py build`)와 사이트 무결성(`verso/check_site.py`), 단위 테스트(`tests/`), 변이 검사(`tests/lean/check_mutations.py`).
4. **CI 전용 확장(`tools/ci_verify.sh`):** 브라우저 동작·피드백·대기 페이지 검사(`tests/test_release_browser.cjs`, `tests/test_feedback_browser.cjs`, `tests/test_stale_browser.cjs`)와 단독 워크북 검사(`tests/lean/check_workbooks.py`).
