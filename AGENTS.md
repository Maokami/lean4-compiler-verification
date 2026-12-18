# 저장소 협업 규칙

- 영어 원고 `verso/ToyJaxBook/ChNN.lean`이 정본이다. 공유 내용을 고칠 때는 한국어판 `verso/ToyJaxBook/Translations/ChNN.lean`을 같은 변경에서 대조해 함께 고치고, 첫 두 줄 지문 헤더를 `python3 verso/translation.py`로 갱신한다. Lean 블록과 기대 출력은 두 판에서 바이트 단위로 같아야 한다. 해당하면 `docs/feedback-maintenance.ko.md`, `docs/korean-translation.ko.md`, `verso/chapter-review.ko.md`를 먼저 읽는다.
- `pilot/checks/**`는 학습자의 답이 통과하는지 정하는 기준이고, `pilot/exercises/**/*.lean`은 학습자가 복사하는 시작 파일이다. 사람이 검토하는 PR에서 이유를 밝히고만 바꾼다. 자동화는 이 파일들을 바꿀 수 없다.
  - 예외는 신설 문항의 새 파일 추가 하나뿐이다. 다음을 모두 만족할 때만 agent가 `pilot/checks/NN/ID.lean`과 `pilot/exercises/NN/ID.lean`을 새로 만들 수 있다. (1) 그 ID가 `origin/main`에 아직 없는 문항이다. (2) owner가 승인한 11장 개편 설계안에 그 ID가 신설 문항으로 적혀 있고, PR 본문에 그 줄을 인용한다(승인된 개편 설계안은 저장소 밖에 있다. 장 원고의 실습 절이나 저장소 안 다른 설계 문서는 근거가 되지 않는다). (3) `git diff --name-status origin/main...HEAD -- pilot/checks pilot/exercises`에 `A`만 나온다. 기존 파일은 한 바이트도 바꾸지 않으며, 수정(`M`)·삭제(`D`)·이름 변경(`R`)·복사(`C`)는 여전히 금지다. (4) PR 본문에 추가한 파일과 해당 ID의 설계 근거 위치를 나열하고 사람이 검토한다.
  - 이 예외는 작성 세션의 agent에만 해당한다. gh-aw 워크플로(`reader-feedback`, `korean-translation`, `pr-revision`)의 쓰기 범위는 넓히지 않는다(`docs/feedback-maintenance.ko.md`, `docs/pr-revisions.ko.md`).
- 원고 변경은 사용자가 PR에서 검토한다. PR을 준비하거나 보완하라는 요청을 병합이나 게시 승인으로 해석하지 않는다.
- 모든 저장소 작업에서 한국어로 설명한다: 현재 작업 단계, 바꾼 것과 검증한 것, 자동화가 다음에 할 일, 사용자에게 남은 정확한 행동(없으면 없다고 명시).
- 로컬 검사, 현재 커밋의 GitHub CI(`Textbook verification`), 병합, 공개 사이트 게시 성공(공개 `release.json`이 병합 커밋을 제공)을 구분해 보고한다. 워크플로 PR이 `main`에 들어가기 전에는 기능이 활성이라고 말하지 않는다. 새 워크플로의 Run workflow 버튼도 그 뒤에야 생긴다.
- 독자 제안 PR, 번역 초안, 사람이 만든 PR은 현재 head의 `Textbook verification`이 통과한 뒤 사람이 병합한다. 자동 병합은 없다. AI 보완 요청은 `docs/pr-revisions.ko.md`의 `/revise`를 쓴다.
- 소유자 대신 secret 등록, 라벨·Issue 생성, branch protection이나 저장소 설정 변경, workflow dispatch를 하지 않는다. 필요한 것은 소유자 작업으로 적는다(`docs/maintenance.md`의 최초 설정).
- gh-aw 워크플로는 `.github/workflows/*.md`를 고친 뒤 gh-aw v1.2.2로 `gh aw compile --no-check-update`와 `python3 scripts/check_workflow_locks.py`를 실행한다. `*.lock.yml`을 손으로 고치지 않는다.
- gh-aw의 출력 정리를 거쳐야 하는 자동화 키는 Markdown 링크 fragment(`#chapter-review-…`, `#finding-…`, `#maintenance-snapshot-…`)로 쓰고 HTML 주석을 쓰지 않는다.
