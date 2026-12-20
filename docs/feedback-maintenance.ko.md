# 독자 의견에서 교재 개정까지

교재 정정은 원본 저장소 `Maokami/lean4-compiler-verification`의 `textbook feedback` 라벨 Issue로 받습니다. 저장소는 public이므로 GitHub 계정이 있는 독자는 Issue 양식(`.github/ISSUE_TEMPLATE/correction.md`)으로 직접 씁니다. 양식이 `textbook feedback` 라벨을 붙이므로 바로 자동 검토 대상이 됩니다. 질문은 Discussions의 Q&A 범주로도 받습니다. 공개 사이트의 독자 의견은 PL 교재와 함께 쓰는 사이트 접수 Worker가 접수 앱 `maokami-pl-reader-intake` 이름으로 같은 라벨 Issue를 만듭니다([사이트 독자 접수](reader-intake.ko.md)).

이 기능은 워크플로 PR이 기본 브랜치 `main`에 병합된 뒤에만 동작합니다.

## 자동 검토

- **Continuous reader feedback**(`.github/workflows/reader-feedback.md`)는 아래 사건이 생기면 검토를 시작합니다. 매일 00:37 UTC(09:37 KST)와 12:07 UTC(21:07 KST) 예약도 대기열을 다시 확인합니다. 예약 실행은 지연되거나 누락될 수 있으며, 두 번째 슬롯은 그 경우를 회수합니다. 같은 리비전은 두 번 제안하지 않습니다. Actions의 **Run workflow**로 수동 실행할 수도 있습니다.
- 열린 `textbook feedback` Issue가 생성·재개되거나 제목·본문이 수정될 때, 해당 라벨이 붙을 때, 사람이 댓글을 작성·수정·삭제할 때 실행합니다. 사이트 접수 App이 Issue를 만든 사건도 포함합니다. PR 댓글, 관련 없는 라벨, 닫힌 Issue, 다른 봇의 사건과 자동화 알림 댓글은 제외합니다.
- 관련 사건은 약 60초 기다린 뒤 최신 내용으로 수집합니다. 한 실행이 끝날 때까지 다음 실행은 대기하며, 연속 사건은 가장 최근 대기 실행으로 모입니다. 진행 중인 AI 검토는 새 댓글 때문에 취소하지 않습니다.
- 한 번에 최대 세 건을 한 PR로 준비하며, 승인 대기 중인 AI 제안이 있으면 다음 제안은 기다립니다. 승인·거부한 동일 리비전은 다시 제안하지 않습니다. 리비전 키는 Issue 제목·본문과 사람이 쓴 댓글의 SHA-256이며, 라벨 변경·봇 알림·수정 시각은 넣지 않습니다.
- 관리자가 AI 제안 PR을 Merge하거나 Close하면 결정 알림 작업이 끝난 뒤 대기 의견을 다시 확인합니다. 이 재확인은 사람이 닫은 같은 저장소의 봇 제안 PR에서만 시작하므로 자동화끼리 서로를 반복 호출하지 않습니다.
- AI는 해당 장의 영어 정본, 한국어판, 실습 시작 파일과 검사 파일, [장 검토 지침](../verso/chapter-review.ko.md)을 대조합니다. 원고를 바꾸는 제안뿐 아니라 이미 반영됨·추가 논의 필요 판단도 근거와 함께 `feedback/reviews/`에 기록합니다.
- AI의 쓰기 범위는 `verso/ToyJaxBook/Ch*.lean`, `verso/ToyJaxBook/Translations/Ch*.lean`, `verso/ToyJaxBook/Glossary.lean`, `feedback/reviews/*.json`뿐입니다. 실습 시작 파일(`pilot/exercises/**`)과 검사 파일(`pilot/checks/**`)은 실습의 정답 기준이므로 AI가 바꿀 수 없습니다. 그런 변경이 필요하면 검토 기록의 `disposition: needs-discussion`으로 남깁니다. 워크플로, 비밀, 배포 설정도 바꿀 수 없고 직접 merge할 권한이 없습니다.
- 격리된 임시 작업 공간에서는 파일 검사·편집·로컬 Git 명령을 실행할 수 있습니다. 저장소에 쓰는 권한은 별도 `safe_outputs` 작업에만 있으며, 허용 경로·파일 8개·패치 256 KB를 검사한 PR 생성 1건으로 제한합니다. AI의 GitHub 조회 도구는 읽기 전용입니다.
- 영어를 고치면 같은 PR에서 한국어 대응 문단도 고치고, `python3 verso/translation.py --chapter N`으로 한국어 파일 첫 두 줄 지문 헤더를 갱신한 뒤 `python3 verso/translation.py --check N`을 실행합니다. 번역만 틀린 경우 한국어판만 고칩니다.

## 사람이 직접 고치는 경우

1. `python3 scripts/reader_feedback.py --queue`로 대기 중인 정정의 리비전 키와 원문 URL을 확인합니다. GitHub 읽기 호출만 합니다.
2. 원고와 함께 `feedback/reviews/<key>.json`을 제출합니다. 필드는 `key`, `source_url`(이 저장소의 Issue URL), `disposition`, `reason_ko`, `target`, `sections`, `validation`입니다. `target`은 `chapter-NN/#절태그` 또는 문단 ID이고, 한국어판 정정이면 앞에 `ko/`를 붙입니다. 변경은 `change`, 원고 유지 결정은 `no-change`, 추가 논의는 `needs-discussion`입니다.
3. PR에는 원문 링크와 실제로 실행한 검사를 적고, 관리자가 `reader proposal` 라벨을 붙입니다. 같은 저장소의 권한 있는 기여자 PR은 검토 중부터 원래 Issue와 연결됩니다. 외부 fork의 검토 기록은 병합 뒤 연결됩니다.
4. 자동 검토가 대기 중이면 [한도와 복구 안내](review-recovery.ko.md)를 확인합니다. 병합된 기록은 다음 검토에서 같은 입력의 중복 제안을 막습니다.

## 관리자의 승인·거부

[검토 대기 목록](https://github.com/Maokami/lean4-compiler-verification/pulls?q=is%3Apr+is%3Aopen+label%3A%22reader+proposal%22)을 엽니다.

1. PR의 원래 의견 링크, 판단 근거, **Files changed**를 확인합니다.
2. **Textbook verification** 검사가 초록색인지 확인합니다. 봇이 연 PR에는 **Reader feedback checks and decisions**가 PR 커밋을 읽기 전용으로 받아 PR CI와 같은 `sh tools/ci_verify.sh`(전체 검사, 공개판 빌드, 실습 ZIP 빌드, 브라우저 검사)를 실행하고 같은 이름의 commit status를 남깁니다. 두 경로의 검사 범위가 같습니다. 실패하면 merge하지 말고 수정 요청을 남깁니다.
3. 관리자가 **Merge pull request** 또는 **Squash and merge**로 병합합니다. 교재 변경을 공개 사이트에 게시하는 일은 병합 뒤 **Verify textbook**의 deploy job이 합니다.
4. **거부:** PR 댓글에 이유를 쓰고 **Comment and close pull request**를 누릅니다. 원래 Issue의 봇 댓글에 결정 기록 링크가 갱신됩니다. 원래 독자의 글은 자동으로 닫거나 삭제하지 않습니다.
5. **다시 논의:** 거부한 PR을 Reopen하거나 원래 Issue에 새 설명을 추가합니다. 새 사람 댓글이나 본문 변경은 다음 자동 검토 대상입니다.

원래 Issue에는 봇 댓글 하나가 제안 생성, 승인, 거부, 공개 사이트 게시 완료를 구분해 갱신됩니다. 병합만으로 게시 완료라고 표시하지 않습니다. 게시 완료는 `github-pages` 배포가 성공하고 그 리비전이 병합 커밋을 포함할 때만 표시합니다.

신뢰된 후속 작업은 같은 저장소의 열린 자동 생성 독자 의견 PR에서 `change`로 기록된 Issue를 찾아 본문 끝의 관리 블록에 `Closes #번호`를 넣습니다. `no-change`·`needs-discussion` 기록과 본문에 출처로만 언급된 Issue는 넣지 않습니다. 검토 뒤 Issue 본문이나 사람 댓글이 바뀌었으면 연결에서 빼고 그 사실을 블록에 적습니다. 관리자가 PR을 병합하면 GitHub가 연결된 Issue를 닫습니다. 게시가 실패해 수정된 교재를 볼 수 없으면 원래 Issue를 **Reopen issue**로 다시 엽니다.

정정 요청 일부만 해결한 경우, 병합 전에 PR 본문에서 `<!-- reader-closes:start -->`부터 `<!-- reader-closes:end -->`까지의 블록 전체를 지웁니다. 바로 앞의 `<!-- reader-closes:managed -->`는 남겨야 후속 작업이 블록을 다시 넣지 않습니다. 본문의 다른 위치에 해당 Issue의 closing keyword가 있으면 지우고, 출처만 남기려면 `Refs #번호`를 씁니다.

사람이 작성한 교재 PR이나 게시를 확인한 뒤 Issue를 닫고 싶은 제안은 `Refs #번호`로 출처를 남기고, 전체 요청을 해결했다면 관리자가 열린 Issue에 `close after publication` 라벨을 붙일 수 있습니다. 승인한 PR의 커밋이 성공한 공개 사이트 배포에 포함되고, 배포된 검토 기록이 모두 `change`이고, 현재 제목·본문·사람 댓글이 검토 당시와 같을 때만 닫습니다. 병합 뒤 다시 열린 Issue는 이 경로에서 닫지 않습니다.

AI가 PR 본문의 연결 표식을 빠뜨려도 변경된 `feedback/reviews/<key>.json`을 데이터로 읽어 원래 의견과 연결하고 중복 검토를 막습니다. 파일명과 키가 같은지, 출처가 이 저장소의 Issue인지 검증하며 PR 코드를 실행하지 않습니다.

교재 App이 연 PR에는 일반 `pull_request` CI도 시작됩니다. App 설정이 없어 기본 Actions 토큰으로 연 PR은 일반 CI가 시작되지 않으므로 위 후속 검사만 **Textbook verification**을 남깁니다. PR 코드는 비밀이 없는 읽기 전용 빌드 작업에서만 실행하고, 알림과 검사 상태 쓰기는 신뢰된 기본 브랜치의 별도 작업에서 합니다. 같은 커밋의 빌드가 실행 중이면 중복 빌드를 만들지 않고, 실패한 빌드는 새 독자 댓글만으로 반복 재시도하지 않습니다. 누구나 쓰는 Issue·댓글에서 시작한 후속(실행 이름 `Reader feedback notices (public event)`)은 알림만 보내고 빌드를 시작하지 않습니다. 이 후속은 PR 본문의 Issue 종료 링크(`Closes #N`)도 바꾸지 않습니다. 그런 PR의 첫 검증은 6시간마다 도는 **Refresh repository status**의 검증 복구(`Recover missing textbook verification`)가 시작하며, 바로 필요하면 **Reader feedback checks and decisions → Run workflow**나 **Refresh repository status → Run workflow**(`dry_run` 끔)로 시작합니다. `main` push 뒤의 게시 후속은 병합된 제안의 게시 알림만 다루고 열린 PR을 검증하지 않습니다. 수정 커밋을 올리거나 **Reader feedback checks and decisions → Run workflow**로 재시도합니다.

## 운영과 확인

Issue·PR의 정리 현황과 운영 장애는 [교재 운영 현황 #8](https://github.com/Maokami/lean4-compiler-verification/issues/8)에서 확인합니다.

AI 실행에는 저장소 secret `ANTHROPIC_API_KEY`가 필요합니다. 키가 없거나 `TEXTBOOK_AI_MODE`가 `auto`가 아니면 `scripts/review_capacity.py`가 모델 호출 전에 멈추고 작업 요약에 수동 경로를 남깁니다. 자동 실행은 UTC 하루 1회까지이며 관리자의 **Run workflow**는 이 상한에서 제외됩니다.

AI 실행 상한은 20분, 35턴, 주 세션 USD 0.70, 실행당 70 AI credits(위협 검사 10 별도)입니다. gh-aw의 별도 위협 검사(Haiku)와 GitHub Actions 사용량까지 포함한 총비용 상한은 아닙니다. 공개 저장소의 표준 GitHub 호스팅 러너는 계정 플랜의 Actions 분을 차감하지 않습니다. 의견이 없거나 검토 대기 PR이 있으면 AI를 호출하지 않습니다. 워크플로 파일을 바꾸면 `gh aw` v1.2.2로 다시 컴파일하고 `python3 scripts/check_workflow_locks.py`로 확인합니다.

정상 운영 확인은 **Continuous reader feedback → Run workflow → smoke_test=true**로 합니다. 교재 대신 검사용 JSON 하나만 담은 `[Smoke test]` PR을 만듭니다. **Textbook verification** 성공을 확인하고 **merge하지 말고 Close**합니다. 이 검사는 실제 독자 글에 알림을 쓰지 않습니다.

PR 생성 권한이 없으면 gh-aw 1.2.2는 `fallback-as-issue: false`에도 대체 Issue를 만들고 실행을 초록색으로 끝낼 수 있습니다. 후속 검사는 이를 실패로 표시하고, 열린 대체 Issue가 있는 동안 일반 AI 검토를 멈춥니다. PR 생성 권한(App 설정 또는 **Settings → Actions → General → Workflow permissions → Allow GitHub Actions to create and approve pull requests**)을 복구하고 `smoke_test=true`로 재검증한 뒤 대체 Issue를 닫아야 일반 검토가 재개됩니다.

실패한 AI 실행은 성공한 검토로 처리하지 않으므로 같은 리비전에서 24시간 보류 뒤 재시도합니다. API 실패는 빈 의견 목록으로 숨기지 않고 실패로 표시합니다. 초록색 실행만 보고 AI가 실행됐다고 판단하지 말고 `agent` 작업이 실제로 실행됐는지 확인합니다.

자동 검사 통과는 수학적·교육적 타당성의 최종 승인이 아닙니다. 그 판단은 관리자가 PR에서 합니다.

## PR 연결 표식

자동 검토는 접수 항목마다 다음 세 줄을 PR 본문에 넣는다. URL은 접수 항목의 `url`(이 저장소의 Issue 주소), KEY는 접수한 리비전의 지문(`key`), NUMBER는 Issue 번호다. 첫 줄의 Markdown 링크 fragment는 gh-aw의 출력 정리를 거쳐도 남는다. 아래 두 HTML 주석은 이전 형식과의 호환용이며 지워질 수 있다. gh-aw가 워크플로 프롬프트의 HTML 주석을 제거하므로 에이전트는 이 문서의 원본에서 형식을 읽는다.

```html
[검토한 의견 리비전](URL#reader-feedback-KEY)
<!-- reader-feedback: KEY -->
<!-- reader-source: issue:NUMBER -->
```

## 사이트 접수 Issue

사이트 접수 Worker가 만든 Issue는 PL 교재와 함께 쓰는 접수 앱 `maokami-pl-reader-intake`가 작성자이고 본문 끝에 `Chapter`, `Edition`, `Passage`, `Book-Source-Commit`, `Kind` 줄이 있습니다([사이트 독자 접수](reader-intake.ko.md)). 자동 검토는 이 Issue의 생성 사건을 받아들이되, 다른 봇의 사건은 무시합니다. 신뢰하는 접수 앱 로그인은 `scripts/reader_feedback.py`의 `READER_INTAKE_LOGINS` 한 곳에 둡니다. 상수가 틀려도 예약 실행은 라벨 Issue를 그대로 수집하므로 검토가 다음 예약까지 늦어질 뿐입니다.

## PR 보완 요청

관리자 PR 댓글의 `/revise 수정할 내용` 또는 현재 커밋에 대한 **Request changes**로 AI에게 같은 PR의 보완을 맡길 수 있습니다. 일반 PR 댓글을 독자 의견으로 수집하는 경로와 별개입니다. 자세한 조건은 [PR 보완 안내](pr-revisions.ko.md)를 따릅니다.

## GitHub App 설정

PR 생성에는 PL 교재와 함께 쓰는 GitHub App `maokami-pl-textbook`을 씁니다(선택). 교재마다 App을 만들지 않습니다. 설정하지 않으면 기본 Actions 토큰으로 PR을 만들며, 이때는 위 **Allow GitHub Actions to create and approve pull requests** 설정이 필요합니다.

1. **Settings → Applications → maokami-pl-textbook → Configure → Repository access**에 이 저장소를 추가합니다. 권한은 아래 표와 같고 사이트 접수 앱과는 별개입니다. 토큰은 워크플로마다 이 저장소 하나로 좁혀 발급합니다.
2. `scripts/automation_common.py`의 `APP_SLUG`는 `maokami-pl-textbook`입니다. App 토큰을 직접 발급하는 일반 워크플로는 `python3 scripts/automation_common.py --check-app-slug`로 slug를 이 상수와 대조하고, 다르면 중단합니다.
3. repository variable `TEXTBOOK_APP_CLIENT_ID`(PL과 같은 값, 설정됨)와 repository secret `TEXTBOOK_APP_PRIVATE_KEY`(같은 App의 PEM 키)를 둡니다. 자세한 순서는 [교재 유지보수](maintenance.md#github-app-설정-선택)에 있습니다.

| 저장소 권한 | 수준 | 사용처 |
|---|---|---|
| Contents | 읽기·쓰기 | 독자 의견·번역 PR 생성 |
| Pull requests | 읽기·쓰기 | PR 생성과 라벨 |
| Actions | 읽기·쓰기 | 사람 PR 사건의 triage 요청 |
| Metadata | 읽기(자동) | 저장소 식별 |
| Workflows 및 기타 권한 | 접근 없음 | 추가 권한 불필요 |

둘 중 하나라도 비어 있으면 App 발급 단계를 건너뛰고(`ignore-if-missing`) `github-actions[bot]`이 PR을 만듭니다. 설정 후 smoke 시험에서 App 작성 PR의 일반 `pull_request` 검사와 후속 **Textbook verification**이 모두 시작되는지 봅니다. 키를 교체할 때는 새 키 생성 → secret 교체 → 다음 발급 성공 확인 → 이전 키 삭제 순으로 진행합니다.
