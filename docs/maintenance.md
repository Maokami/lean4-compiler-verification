# 교재 유지보수

이 문서는 교재 저장소의 자동화 전체를 한곳에 모은다. 각 기능의 자세한 운영은 링크한 문서에 있다. 워크플로는 `main`에 병합된 뒤에만 활성이다. 새 워크플로 파일의 **Run workflow**(workflow_dispatch)도 파일이 기본 브랜치에 있어야 나타난다.

## 자동화 지도

| 워크플로 | 시작 | 하는 일과 출력 | 한도 |
|---|---|---|---|
| **Verify textbook** (`book.yml`) | push, PR, 수동 | 필수 검사 이름 `Textbook verification`인 검증 job과 GitHub Pages 게시(`main` push와 `main`의 수동 실행, `PAGES_ENABLED=true`일 때) | – |
| **Chapter maintenance** (`maintenance.yml`) | 월 01:17·월 13:47·화 06:23 UTC, 수동(`chapter=auto` 기본) | 로컬 Qwen3-4B로 실습 하나를 검토하고 `review.json` artifact(90일)를 남긴다. 아래 절 | API 비용 없음 · 최대 70분 |
| **Continuous chapter review** (`chapter-review.md`) | 월 02:37·월 15:07·화 07:53 UTC, `main`의 장·실습 push, 수동 | Claude가 한 장을 검토해 finding이 있으면 `[Chapter review]` Issue 하나. [장 검토 AI](chapter-review.ko.md) | sonnet USD 0.50/24턴/20분/50 AIC · 하루 자동 1회 |
| **Continuous reader feedback** (`reader-feedback.md`) | `textbook feedback` Issue·사람 댓글, 매일 예약, 수동 | 수정 PR `[Reader feedback]` 하나. [독자 의견 유지보수](feedback-maintenance.ko.md) | sonnet USD 0.70/35턴/20분/70 AIC · 하루 자동 1회 |
| **PR activity** (`pr-activity.yml`) | `main`으로 향하는 PR의 열기·편집·닫기·push·라벨·ready·draft | 깨우기 신호만(권한·비밀값·checkout 없음). 아래 세 워크플로가 이 실행의 완료로 깨어나 `scripts/pr_event.py`로 GitHub API에서 PR을 다시 확인한다 | AI 없음 |
| **Reader feedback checks and decisions** (`reader-feedback-followup.yml`) | PR activity 완료, AI·게시 워크플로 완료, 닫힌 제안 복구·검증 복구 dispatch | 봇 PR head를 PR CI와 같은 `sh tools/ci_verify.sh`(전체 검사, 공개판, 실습 ZIP 빌드, 브라우저 검사)로 검증해 commit status `Textbook verification` 기록, 원 Issue 알림 | AI 없음 |
| **Continuous Korean translation** (`korean-translation.md`) | 영어 장·용어 push, 매일 예약, 수동 | 한 장의 draft PR `[Korean translation]`. [한국어판 갱신](korean-translation.ko.md) | sonnet USD 0.70/45턴/30분/70 AIC · 하루 자동 1회 |
| **Continuous PR revision** (`pr-revision.md`) | 소유자의 `/revise` 댓글, 현재 head의 Request changes | 같은 PR에 커밋 하나와 댓글 하나. [PR 보완 요청](pr-revisions.ko.md) | sonnet USD 0.70/40턴/25분/70 AIC · 요청마다 |
| **Continuous issue and PR triage** (`maintenance-triage.md`) | 사람의 Issue·댓글·PR 사건, 수동 | #8 본문 교체. [Issue·PR 정리 현황](maintenance-triage.ko.md) | sonnet USD 0.20/16턴/10분/20 AIC · 하루 자동 2회 |
| **Queue maintenance after PR changes** (`maintenance-dispatch.yml`) | PR activity 완료 중 사람의 PR 열기·닫기·다시 열기·draft 변경 | triage dispatch | AI 없음 |
| **Verify maintenance dashboard publication** (`maintenance-publication.yml`) | AI 워크플로 완료 | triage가 실제로 #8을 갱신했는지 확인, 실패 시 복구 안내 | AI 없음 |
| **Refresh repository status** (`maintenance-status.yml`) | Issue 사건, PR activity와 워크플로 완료, 6시간마다, 수동 | #8의 사실 댓글 갱신, 주간 검토 누락 보정, 열린 봇 PR의 검증 복구(예약·수동만), 닫힌 독자 제안의 후속 복구 | AI 없음 |
| **Check published textbook revision** (`pages-audit.yml`) | 매일 04:17 UTC, 수동 | Pages가 제공하는 파일과 `main` 빌드 대조 | AI 없음 |

이 저장소는 `pull_request_target`을 쓰지 않는다(소유자 결정, 템플릿 v0.4.0부터 `check_template_drift.py --strict`가 검사한다. 현재 판은 v0.7.1). PR 사건은 읽기 전용 `PR activity`가 깨우기 신호로만 남기고, 권한이 필요한 후속은 기본 브랜치 코드로 도는 `workflow_run`에서 실행한다. 후속은 그 실행이 만든 데이터를 읽지 않고 `scripts/pr_event.py`가 GitHub API의 run·PR·Issue 이벤트로 PR 하나를 확인한 뒤에만 움직인다. 후보 PR은 기준 브랜치, head 저장소, head 브랜치, head 또는 병합 커밋이 run과 모두 맞아야 한다. 판단은 이벤트 action이 아니라 PR의 현재 상태로 한다. 설계는 `textbook-template`의 `docs/pull-request-target.ko.md`에 있다.

- **상태 사건의 소유 run(v0.4.1, #28).** 열기·닫기·다시 열기·draft 변경은 사건마다 같은 head 저장소·브랜치의 PR activity 실행 하나만 싣는다. 사건 뒤 실행을 오래된 순서로 보며, 앞 실행이 실패했거나, 끝나기 전에 다른 head 커밋의 push 실행이 생겼거나(`superseded`), 미완료 앞 실행 때문에 보류하고 끝났으면(`deferred`) 다음 실행에 넘긴다. push에 밀리지 않은 앞 실행이 아직 돌고 있으면 뒤 실행은 사건을 가져가지 않는다. 그래서 직후의 라벨 신호는 triage를 다시 요청하지 않고, 열자마자 push해도 완료 순서와 무관하게 열기가 정확히 한 번 triage를 깨운다. 남은 경계가 하나 있다. 앞 실행이 끝난 뒤 그 후속이 PR을 읽기 전 몇 초 사이에 push가 들어오면, 앞 실행의 후속은 head가 바뀐 PR을 찾지 못하고 push 실행은 사건을 넘겨받지 않아 triage가 요청되지 않는다(템플릿 v0.4.1이 받아들인 경계, `tests/test_pr_event.py`가 고정). 이 교재의 triage에는 일일 예약이 없다. 다음 사람 Issue·댓글 사건이나 수동 실행(**Continuous issue and PR triage → Run workflow**)이 현재 열린 PR을 다시 읽어 따라잡고, 그 전에도 #8 상태 댓글에는 PR이 보인다.
- **같은 PR 후속의 직렬화.** 빠른 후속과 닫힌 PR 복구는 head 저장소·브랜치로 같은 동시성 그룹(`pr_head`)에 든다. 큐 재개는 PR마다 한 job(`reader-feedback-resume-queue-pr-N`)이 dispatch 직전에 다시 확인한다. POST 전에 PR head 커밋 상태 `Reader feedback queue`에 `pending`(`Resuming after <closed_at>`)을 쓰고, 수락되면 `success`(`Resumed after <closed_at>`)로 바꾼다. 명확한 HTTP 4xx 거절만 `error`로 정리해 재시도를 허용한다. 응답 유실이나 수락 뒤 영수증 쓰기 실패에서는 `pending`이 남아 두 번째 POST를 막는다. `closed_at` 뒤 큐를 실제로 점검한 `workflow_dispatch`·`schedule` 실행도 재개로 센다. 다른 PR의 댓글로 생긴 실행은 세지 않는다. 다시 열었다 닫으면 `closed_at`이 바뀌어 한 번 더 재개한다.
- **공개 사건에서 시작한 후속은 알림만(#38).** Continuous reader feedback과 Continuous PR revision은 누구나 쓰는 Issue·댓글로도 돈다. 상위 실행의 이벤트가 `push`·`schedule`·`workflow_dispatch`가 아니고, 원래 실행자와 재실행 요청자가 모두 저장소 소유자도 아니면 후속의 실행 이름이 `Reader feedback notices (public event)`가 된다. 이 후속은 원 Issue 알림만 맞추고 열린 봇 PR의 빌드와 `pending` 상태 기록, PR 본문의 Issue 종료 링크(`Closes #N`) 정리를 하지 않는다(`feedback_actions.trusted_origin`). 소유자가 독자 실행을 재실행해도 공개 기원으로 남는다. 빠진 검증은 아래 검증 복구가 맡는다.
- **완료된 실행의 워크플로 식별(템플릿 v0.5.1).** `workflow_run.name`에는 상위 실행의 `run-name`이 들어가므로 워크플로 파일은 `workflow_run.path`로 가린다(대시보드 갱신, 후속의 생산자·게시 판별, 대시보드 게시 확인). `on.workflow_run.workflows`에는 그대로 YAML의 `name:`을 적는다.
- **열린 봇 PR의 검증 복구(#38).** 예약과 수동 실행의 `reconcile`은 같은 저장소의 열린 봇 제안·번역 초안 중 10분 넘게 바뀌지 않았고 head에 `Textbook verification` 상태가 없거나 멈춘 `pending`인 PR이 있으면 followup을 `retry_failed=false`로 한 번 dispatch한다(실행 이름 `Recover missing textbook verification`). 그 PR이 바뀐 뒤 성공한 복구가 있으면 다시 요청하지 않고, 그 PR의 현재 head에 검증 상태를 남긴 복구가 세 번 실패하면 그 PR만 head가 바뀔 때까지 건너뛴다. 다른 PR 때문에 요청된 복구 후속과 그 밖의 자동 후속도 그 head를 다시 빌드하지 않는다. 수동 실행(`retry_failed` 켬)은 다시 빌드한다. 다른 PR을 검증하다 실패한 실행이나 자기 검증이 진행 중이라 이 PR을 건너뛴 실행은 세지 않으므로, 새로 열린 PR의 첫 검증과 멈춘 `pending`의 복구를 막지 않는다. `reconcile` job은 예약·수동 실행끼리 따로 줄을 서므로(`maintenance-reconcile-trusted`) 공개 사건의 실행이 대기 중인 예약 실행을 교체하지 않는다. 실패한 검증은 다시 빌드하지 않는다. 다시 시도하려면 수정 커밋을 올리거나 **Reader feedback checks and decisions → Run workflow**를 쓴다.
- **닫힌 PR 복구.** 신호가 오지 않은 경우(처음 기여하는 포크의 승인 대기, 병합 충돌, PR에서 `pr-activity.yml`을 바꾼 경우)는 `reconcile`이 최근 7일 안에 닫힌 독자 제안마다 `Recover PR #N follow-up`을 `pr_head`와 함께 한 번 dispatch해 알림과 큐 재개를 맞춘다. 그 사이 다시 열린 PR은 복구 후속이 건너뛴다.
- **triage 대기열.** PR 사건의 triage는 `maintenance-dispatch.yml`이 App 토큰으로 dispatch한다. triage에는 `workflow_run` 트리거가 없고 `queue: max`로 기다리는 실행을 교체하지 않으므로, PR activity 후속의 완료가 대기 중인 triage dispatch를 취소하지 않는다(PL #121에서 본 회귀).

보정기의 요청 범위는 다음과 같다. 같은 저장소의 `workflow_run`이라도 공개 댓글이나 포크 PR 활동에서 시작한 연쇄일 수 있어 실행의 저장소만으로는 출발점을 알 수 없다. 그래서 유료 AI를 부르는 주간 검토 보정과 열린 봇 PR의 검증 복구는 예약과 수동 실행에서만 요청한다(`automation_reconcile.paid_wakeup`, 템플릿 v0.4.1의 `merge_wakeup`과 같은 판단). 같은 이유로 닫힌 제안 복구의 독자 의견 큐 재개(유료 큐)도 예약과 수동 실행에서만 요청한다. 그 밖의 사건에서 깨어난 보정기는 알림만 맞추는 복구(`resume_queue=false`, 실행 이름 `Recover PR #N notice`)를 요청하고, 이 영수증은 뒤의 예약·수동 실행이 큐 재개까지 하는 복구(`Recover PR #N follow-up`)를 막지 않는다. 빠른 경로(PR activity 후속)의 큐 재개는 그대로다.

| 깨우는 사건 | 대시보드 갱신(`refresh`) | 주간 검토 보정 | 닫힌 제안 복구 | 병합·검증 복구 |
|---|---|---|---|---|
| 6시간마다 예약(`schedule`) | 갱신 | 요청 | 요청(큐 재개 포함) | 검증 복구 요청. 병합 복구는 없음(번역 자동 병합 없음) |
| 수동 실행(`workflow_dispatch`) | 갱신 | 요청(`dry_run` 기본값 참) | 요청(큐 재개 포함, `dry_run` 기본값 참) | 검증 복구 요청(`dry_run` 기본값 참) |
| Issue·댓글 사건 | 갱신 | 요청 안 함 | 알림만 요청 | 요청 안 함 |
| PR activity(같은 저장소·포크) | 갱신 | 요청 안 함 | 알림만 요청 | 요청 안 함 |
| 같은 저장소 워크플로 완료(triage, 독자 의견, followup 등) | 갱신 | 요청 안 함 | 알림만 요청 | 요청 안 함 |

AI 워크플로는 모두 GitHub Agentic Workflows(gh-aw) v1.2.2의 Markdown 원본(`.github/workflows/*.md`)과 컴파일된 `.lock.yml`이다. 신뢰된 기본 브랜치 Python 수집 단계 → 읽기 전용 Claude → Haiku 위협 검사 → 허용 경로·크기를 검사하는 쓰기 단계로 나뉜다. AI는 병합, 닫기, 라벨 변경, 승인을 할 수 없다. 키가 없으면 모든 AI 워크플로가 모델 호출 전에 멈추고 수동 경로를 요약에 남긴다. [자동 검토가 멈췄을 때](review-recovery.ko.md)

`.md`를 고치면 lock을 다시 만든다. lock 일치는 `python3 scripts/check_workflow_locks.py`가 검사한다.

```sh
gh extension install github/gh-aw --pin v1.2.2
gh aw compile --no-check-update
python3 scripts/check_workflow_locks.py
```

## 로컬 Qwen 장 검토 (Chapter maintenance)

한 번에 한 장의 실습 하나를 검토한다. 근거는 Verso 원고에서 고른다. 선택한 실습의 영어·한국어 실습 절(문제 문장, 힌트, `cp -n`·검사 명령)과 장 끝 풀이 절(```` ```lean -keep ```` 블록), 그리고 `pilot/exercises/NN/ID.lean` 시작 파일과 `pilot/checks/NN/ID.lean` 검사 파일이다. 숨은 설정 블록(```` ```lean -show ````)과 다른 실습의 절은 넣지 않는다.

결정적 검사가 먼저 돈다.

- 두 원고의 `cp -n 원본 대상` 줄에서 원본 인자가 실제 시작 파일 경로(`pilot/` 기준)와 같은지 본다. `./exercises/…`와 `exercises/…`는 같다. 틀리면 모델이 그 수정을 빠뜨릴 수 없다(`basis: starter_path_check`).
- 시작 파일과 풀이 블록의 `def`/`theorem` 이름이 다르고 검사 파일이 풀이 쪽 이름을 실제 식별자로 쓰면 이름 수정 후보를 만든다. 줄 주석, 중첩 블록 주석, 문자열 안의 이름은 근거에서 뺀다.
- 정렬된 영·한 블록에서 인라인 코드와 행렬 모양(`2×3`)이 하나씩만 다르면, 또는 코드 블록의 한 줄만 다르면 교체 후보를 만든다. 한글이 든 자리표시자(`Copy-Item 원본 사본`)는 번역이므로 후보가 아니다.

후보가 없으면 각 언어의 실습 문장·힌트·명령·풀이와 Lean 선언을 발췌해 모델이 직접 검토한다. 출력 `review.json`의 `status`는 `no_findings` 또는 `needs_human_review`이고, finding마다 SHA·실습·두 인용·교체 전후 문구·`verification` 셸 명령이 있다. `verification`은 저장소 루트에서 수정 후 실행하며 종료 코드 0이면 인용한 근거와 수정된 줄이 맞는다는 뜻이다. `model_note`는 모델의 설명일 뿐 적용·검증 기록이 아니다. 의미상의 타당성은 사람이 두 문맥을 읽고 판단한다.

runner는 llama.cpp b7760과 공개 Qwen3-4B GGUF를 받아 SHA-256을 확인하고 loopback에서 추론한다. 원고를 모델 서비스로 보내지 않는다. 새 입력마다 약 2.52 GB 다운로드와 private runner 시간이 든다.

### 회전과 예약 누락 대비

- 회전 주는 일요일 00:00 UTC에 시작한다. 주 번호가 장(11주에 열한 장, 00–10장)과 실습(같은 장을 다시 방문할 때 다음 실습)을 정한다. 장 번호는 `주 % 11`, 실습 번호는 `(주 // 11) % 그 장의 실습 수`다. 실습이 가장 많은 1장(10개)을 열 번 방문하는 110주 안에 67개 실습(장별 6, 10, 5, 5, 3, 7, 7, 8, 6, 5, 5개)을 모두 고른다.
- 예약은 같은 주에 세 슬롯(월 01:17, 월 13:47, 화 06:23 UTC)이다. 예약 실행은 지연되거나 누락될 수 있다. 같은 주의 모든 슬롯은 같은 실습을 고르고, 그 주에 그 실습의 보관 결과가 이미 있거나 같은 입력 키의 결과가 있으면 다운로드부터 건너뛴다. 같은 입력은 concurrency 그룹 `textbook-<키>`로 직렬화한다.
- 수동 실행의 `chapter` 기본값은 `auto`이고 예약과 같은 회전을 따른다. 실행의 최초 생성 시각이 주를 정하므로 재실행도 같은 자료를 검토한다. 지난주를 다시 돌리려면 `rotation_date`에 그 주의 날짜를 준다.
- 화요일 12:00 UTC까지 그 주에 실제로 검토한 회전 실행이 없으면 **Refresh repository status**의 보정기가 `chapter=auto`로 dispatch한다(검토 없이 끝난 요청은 24시간 뒤 재요청, 주 2회까지). #8 사실 댓글에 이번 주 실행 여부와 누락이 표시된다. [예약 실행 확인](review-recovery.ko.md#예약-실행-확인)
- 장의 영어 원고가 아직 없으면 모델을 받지 않고 요약에 이유만 남긴다.

### 수동 실행 예

```sh
gh workflow run maintenance.yml --ref main                       # 이번 주 회전(chapter=auto)
gh workflow run maintenance.yml --ref main -f rotation_date=2026-12-07
gh workflow run maintenance.yml --ref main -f chapter=07 -f exercise=C07-PREDICT
python3 tools/review_chapter.py --scheduled-at 2026-12-07 --selection   # 그 주에 고를 실습
```

run 요약의 `no_findings`는 선택한 자료에서 모델이 제안을 내지 않았다는 뜻이다. `needs_human_review`면 artifact의 `review.json`을 연다. 공백, 중복 줄, 인용에서 확인할 수 없는 교체 문구, 잘린 추론은 실패로 끝나 다음 슬롯이나 수동 실행에서 다시 시도된다. repository variable `TOY_JAX_WEEKLY=true`가 예약 검토와 그 보정을 켠다. 삭제하거나 `false`로 두면 둘 다 멈춘다.

## 최초 설정 (소유자 작업)

자동화는 아래 항목을 만들거나 바꾸지 않는다. 모두 소유자가 GitHub 설정에서 한다. 2026-12-07 기준 상태를 함께 적는다.

| 항목 | 이름 | 용도 | 상태와 없을 때 |
|---|---|---|---|
| Secret | `ANTHROPIC_API_KEY` | 모든 gh-aw Claude 실행 | **등록됨(2026-12-07).** 비우면 AI 워크플로가 모델 호출 전에 멈추고 수동 경로를 요약에 남긴다 |
| Variable | `GH_AW_DEFAULT_MAX_DAILY_AI_CREDITS` | gh-aw 일일 크레딧 관문(1 AIC = USD 0.01). 모든 lock이 `vars.GH_AW_DEFAULT_MAX_DAILY_AI_CREDITS \|\| '5000'`으로 참조 | **300 설정됨.** 비우면 5000(USD 50)이 적용되므로 비우지 않는다 |
| Variable | `TEXTBOOK_AI_MODE` | `auto`(기본)/`manual` 긴급 정지 | 미설정 = `auto` |
| Variable | `TOY_JAX_WEEKLY` | 로컬 Qwen 예약 검토와 그 보정 | `true` 설정됨 |
| Variable | `RECONCILE_DRY_RUN` | 보정기 미리보기 | 미설정 = 예약 보정은 실제 dispatch |
| Variable + Secret | `TEXTBOOK_APP_CLIENT_ID`, `TEXTBOOK_APP_PRIVATE_KEY` | PL 교재와 함께 쓰는 App `maokami-pl-textbook`. 아래 절 | client ID 변수는 설정됨. private key는 소유자가 등록한다. 둘 중 하나라도 없으면 기본 Actions 토큰을 쓰고, 봇 PR 검증은 후속 워크플로의 commit status로 대신한다 |
| Variable | `READER_INTAKE_ENDPOINT`, `READER_INTAKE_SITEKEY` | PL과 함께 쓰는 사이트 접수 Worker([사이트 독자 접수](reader-intake.ko.md)) | 미설정 = 접수 버튼 없이 초안 복사만. Worker가 이 교재를 받게 된 뒤 PL과 같은 값으로 설정한다 |
| Variable | `DISCUSSIONS_REPO_ID`, `DISCUSSIONS_CATEGORY_ID`, `DISCUSSIONS_CHAPTER_CATEGORY_ID` | 장 페이지의 독자 질문(Q&A)과 giscus 장 토론(General). DT 교재와 같은 이름 | **설정됨(2026-12-08).** 셋 중 하나라도 비면 패널을 만들지 않는다. giscus 앱의 Repository access에 이 저장소가 있어야 한다(추가됨) |
| Pages + Variable | Settings → Pages Source **GitHub Actions**, `PAGES_ENABLED` | `book.yml` deploy job과 `pages-audit.yml`의 게시 관문 | 소유자가 Pages를 켜고 `true`로 설정한다. 없으면 검증만 하고 게시하지 않는다 |
| Secret | `COPILOT_GITHUB_TOKEN` | lock이 참조하지만 Claude 엔진에는 필요 없음 | 등록하지 않는다 |
| Label | `textbook feedback`, `reader proposal`, `chapter review`, `translation: retry` | 수집과 결정 기록의 키 | 생성됨 |
| Issue | #8 `[Maintenance] 교재 운영 현황` | 상태판. 번호와 제목이 코드에 고정됨(`scripts/automation_common.py`) | 생성됨. 제목을 바꾸면 상태판 쓰기가 실패한다 |
| Branch protection | `main`의 필수 검사 `Textbook verification` | 병합 관문 | **`Textbook verification`이 `main`에서 한 번 성공한 뒤** 소유자가 Settings → Branches에서 지정한다. 그 전에는 필수 검사가 아니다 |
| 결제 | Claude API 월 예산(공개 저장소의 표준 GitHub 호스팅 러너는 Actions 분을 차감하지 않는다) | | 아래 예산 절 |

### GitHub App 설정 (선택)

교재마다 App을 만들지 않고 PL 교재의 `maokami-pl-textbook`(Contents·Pull requests·Actions 읽기·쓰기, Webhook 없음)을 함께 쓴다. App이 만든 PR은 일반 PR CI를 시작하고, App이 push한 병합은 다음 워크플로를 시작한다. 모든 토큰 발급은 `owner: ${{ github.repository_owner }}`, `repositories: ${{ github.event.repository.name }}`로 이 저장소 하나에만 쓸 수 있게 좁힌다(`maintenance-dispatch.yml`, gh-aw safe outputs). 코드의 slug는 `scripts/automation_common.py`의 `APP_SLUG`와 `korean-translation.md`의 `bots:`이고, plain YAML job은 발급된 slug를 `python3 scripts/automation_common.py --check-app-slug`로 대조한다.

1. GitHub **Settings → Applications → maokami-pl-textbook → Configure → Repository access**에 이 저장소를 추가한다(installation과 client ID는 그대로).
2. 변수 `TEXTBOOK_APP_CLIENT_ID`는 PL과 같은 값으로 설정돼 있다.
3. 개인 계정에는 계정 수준 Actions 비밀값이 없으므로 private key는 저장소마다 등록한다. PL에 등록한 PEM 파일이 있으면 `gh secret set TEXTBOOK_APP_PRIVATE_KEY -R Maokami/lean4-compiler-verification < key.pem` 한 줄이다. 파일이 없으면 App 설정 **Private keys → Generate a private key**로 새 키를 받아 같은 명령으로 등록하고 파일을 지운다. 새 키를 만들어도 PL에 등록된 기존 키는 계속 유효하다.

1단계 전에 2–3단계 값이 모두 있으면 토큰 발급이 실패하므로, 저장소 추가를 먼저 한다.

App 변수나 키가 비어 있으면 gh-aw의 `github-app … ignore-if-missing: true`와 각 job의 조건으로 기본 토큰을 쓴다. 이때 Actions가 PR을 만들려면 Settings → Actions → General의 “Allow GitHub Actions to create and approve pull requests”가 필요하다(현재 꺼짐). App을 쓰면 꺼 둔 채로 둘 수 있다.

## 예산

소유자가 정한 하루 300 AIC(USD 3)를 자동 실행의 저장소 합계 상한으로 둔다. 장부나 artifact 없이, 소스에 고정한 실행당 상한과 하루 자동 실행 횟수의 곱으로 맞춘다.

1. **한 줄 대기열.** 다섯 유료 워크플로는 workflow `concurrency` 그룹 `textbook-ai` 하나를 공유하고 `cancel-in-progress: false`, `queue: max`로 줄을 세운다. 모델은 저장소 전체에서 한 번에 하나만 돈다. 기다리는 실행은 취소되지 않는다.
2. **실행당 상한.** agent `max-ai-credits`와 위협 검사 `safe-outputs.threat-detection.max-ai-credits`(10, gh-aw 기본 400 대신 소스에 고정)의 합. 주 세션 `--max-budget-usd`, `max-turns`, `timeout-minutes`가 같은 실행을 한 번 더 묶는다.
3. **하루 자동 실행 횟수** (`scripts/review_capacity.py`의 `DAILY_AUTOMATIC_RUN_LIMITS`, 00:00 UTC 갱신). Claude 단계가 실제로 시작된 자동 시도만 센다. 할 일이 없거나 앞 단계에서 멈춘 시도는 세지 않는다.
4. **agent job 안의 관문.** 수집 단계(pre_activation)의 검사와 별도로 agent job의 첫 단계가 `review_capacity.py <워크플로> --gate`로 같은 횟수 상한을 다시 확인한 뒤에야 Claude 단계로 간다. GitHub에서 실패한 job만 다시 실행하면 앞 job의 출력은 재사용되지만 agent job은 처음부터 다시 돌므로, 이 관문도 다시 돈다. 그래서 자동 실행을 재실행해 상한을 넘을 수 없다. 두 검사는 자동 시도마다(첫 시도와 재실행 모두) 실행이 만들어진 시각도 확인한다. 어제 00:00 UTC보다 먼저 만들어진 실행은 모델을 부르지 않고 멈춘다. 공용 대기열에서 하루 넘게 기다린 실행이나 봇이 다시 실행한 오래된 실행이 여기에 해당하며, 그 일은 다음 자동 실행이나 수동 실행이 맡는다. 횟수를 셀 때는 그보다 하루 앞(그저께 00:00 UTC)부터 만들어진 실행을 읽는다. 그래서 허용된 시도의 모델 단계는 자정을 넘겨 시작해도 이후의 모든 검사가 센다.
5. gh-aw의 워크플로별 일일 관문 `GH_AW_DEFAULT_MAX_DAILY_AI_CREDITS`(300)는 그대로 둔다. 워크플로마다 따로 세므로 저장소 합계는 아래 표가 보장한다.

| 워크플로 | 실행당 상한 (agent + 위협 검사) | 하루 자동 실행 | 하루 최대 |
|---|---|---|---|
| 장 검토 (`chapter-review`) | 50 + 10 = 60 | 1 | 60 |
| 독자 의견 (`reader-feedback`) | 70 + 10 = 80 | 1 | 80 |
| 한국어 번역 (`korean-translation`) | 70 + 10 = 80 | 1 | 80 |
| Issue·PR 정리 (`maintenance-triage`) | 20 + 10 = 30 | 2 | 60 |
| PR 보완 (`pr-revision`) | 70 + 10 = 80 | 0 (소유자 `/revise`만) | 0 |
| **합계** | | | **280 ≤ 300** |

예약 슬롯이 하루 상한보다 많은 워크플로(장 검토 월 2회, 독자 의견·번역 하루 2회)에서 두 번째 슬롯은 앞 슬롯이 모델을 부르지 않고 끝났을 때를 위한 예비다. 표의 상한이나 횟수를 바꾸면 `tests/automation/test_review_capacity.py`가 합계가 300 이하인지 확인한다.

사람이 **Run workflow**로 시작한 실행, 사람이 다시 실행한 시도, 소유자의 `/revise`는 횟수 상한에서 빠지는 소유자의 명시적 지출이며 위 합계 밖이다. 한 번에 각각 위 실행당 상한까지 쓴다. `TEXTBOOK_AI_MODE=manual`이면 관문은 사람의 실행도 멈춘다.

주 세션 한도는 위협 검사(Haiku)와 Actions 사용 시간을 포함한 총비용 상한이 아니다. PL 교재의 실측(2026-11-26–12-03, 주 USD 45.50, 그중 자동 사건 triage가 78%)을 바탕으로 이 교재는 triage를 사람의 사건으로만 시작한다. 처음 2주 동안 각 실행 로그의 `AI Credits:` 줄을 모아 실제 비용을 확인하고 월 예산과 위 상한을 조정한다.

저장소가 2026-12-08 public으로 바뀌어 표준 GitHub 호스팅 러너 시간은 더 이상 계정의 월 포함 분에서 차감되지 않는다. 실행 시간 자체는 그대로다. gh-aw 실행 하나는 job 다섯 개가 각각 분 단위로 올림 계산되고, 모델을 부르지 않고 끝나는 실행도 pre_activation과 conclusion에 몇 분이 든다. 로컬 Qwen lane은 새 입력마다 최대 70분이다. 상태판 갱신은 6시간마다로 줄였다. [Billing](https://github.com/settings/billing)에서 사용량을 확인한다.

## 병합 뒤에만 확인할 수 있는 것

- 새 워크플로의 Run workflow 버튼과 dispatch(파일이 `main`에 있어야 한다)
- 각 AI 워크플로의 끝에서 끝까지 실행. `ANTHROPIC_API_KEY` 등록 전에는 수동 경로 요약만 확인할 수 있다. 독자 의견은 `smoke_test` dispatch로 PR 생성과 `Textbook verification` 상태까지 먼저 확인한다
- 예약 슬롯의 실제 실행과 보정기의 dispatch
- `Textbook verification`의 `main` 성공 뒤 필수 검사 지정
