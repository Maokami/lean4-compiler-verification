# 자동 검토가 멈췄을 때

정정 Issue, 장 검토 Issue, 제안 PR은 GitHub에 남습니다. 모델이나 Actions를 쓸 수 없는 동안에도 관리자는 아래 명령으로 같은 대기열을 읽을 수 있습니다. 저장소 루트에서 GitHub CLI에 로그인한 상태로 실행합니다. 모두 읽기 전용 조회이고 Actions dispatch나 결제를 일으키지 않습니다.

```sh
python3 scripts/reader_feedback.py --queue          # 독자 의견 대기열
python3 scripts/chapter_review_intake.py --queue    # 장별 입력 키와 검토 여부
python3 scripts/translation_intake.py --queue       # 한국어 번역 대기열
python3 verso/translation.py --help                 # 번역 지문과 대응 검사
python3 tools/review_chapter.py --chapter 03 --selection   # 로컬 Qwen lane이 고를 실습
sh tools/verify.sh                                  # 저장소 검사(CI는 여기에 공개판·브라우저 검사를 더한 tools/ci_verify.sh)
```

각 항목의 링크를 열어 원문을 읽고, 원고 수정과 검토 기록은 [공통 PR 절차](feedback-maintenance.ko.md)를 따릅니다. 필요한 도구는 저장소에 고정한 Lean/Lake(`elan`), Python 3, GitHub CLI와 gh-aw v1.2.2입니다.

## 어디에서 멈췄는지 확인하기

| 관찰 | 관리자가 선택할 수 있는 경로 |
|---|---|
| GitHub 작업이 대기 중이거나 job을 하나도 시작하지 못함 | 실행의 annotation, [GitHub Status](https://www.githubstatus.com/), 동시 실행 중인 작업을 확인합니다. |
| **Actions 분 소진(private이던 때)** | 이 저장소는 2026-12-08 public으로 바뀌어 표준 GitHub 호스팅 러너가 계정의 월 포함 분을 쓰지 않습니다. 다시 private으로 돌리면 사용 시간이 월 포함 분에서 차감되고, 넘으면 결제 수단·예산 설정에 따라 과금되거나 모든 워크플로가 멈춥니다. [Billing & licensing](https://github.com/settings/billing)에서 Actions 사용량과 예산을 확인합니다. gh-aw 실행 한 번은 job 5개(pre_activation, activation, agent, detection, safe_outputs/conclusion)로 나뉘고 job마다 분 단위로 올림 계산됩니다. 로컬 Qwen lane은 실행마다 약 2.52 GB를 받고 최대 70분을 씁니다. [과금 기준](https://docs.github.com/en/billing/concepts/product-billing/github-actions) · [Actions 제한](https://docs.github.com/en/actions/reference/limits) |
| Claude API에서 429 또는 일시적 529 발생 | 429에서는 응답의 `retry-after`를 따르고 요청 빈도와 동시성을 낮춥니다. 529는 서비스 과부하이므로 복구 뒤 다시 시도합니다. [API 제한](https://platform.claude.com/docs/en/api/rate-limits) · [오류 코드](https://platform.claude.com/docs/en/api/errors) |
| Claude API의 잔액 또는 지출 한도 부족 | [Claude Console Billing](https://platform.claude.com/settings/billing)에서 잔액과 Limits를 확인합니다. 키 오류나 권한 오류는 자격 증명과 조직을 먼저 확인합니다. |
| gh-aw 일일 크레딧 관문에서 멈춤 | lock의 `daily-ai-credits-workflow-guardrail` 단계가 저장소 변수 `GH_AW_DEFAULT_MAX_DAILY_AI_CREDITS`(1 AIC = USD 0.01)를 넘었다고 판단한 경우입니다. 다음 날까지 기다리거나 소유자가 변수를 조정합니다. 변수가 비면 lock 기본값 5000(USD 50)이 적용되므로 비워 두지 않습니다. |
| **agent job의 관문에서 멈춤** | agent job의 `Gate this attempt on the daily AI run cap` 단계가 `UTC daily automatic run limit (N) reached before the model step`으로 실패하면 그날 자동 실행 횟수를 이미 다 쓴 상태에서 자동 실행(또는 봇의 재실행)이 모델 단계에 도착한 것입니다. Claude 단계는 시작되지 않았으므로 비용은 들지 않았습니다. 다음 날 00:00 UTC 뒤 예약 실행을 기다리거나, 사람이 **Run workflow**로 실행합니다. 유료 실행은 그룹 `textbook-ai`로 한 줄로 서므로 앞 실행이 끝날 때까지 대기 중으로 보일 수 있습니다. `This run was created before 00:00 UTC yesterday`이면 실행이 너무 오래 기다렸거나 오래된 실행을 봇이 다시 실행한 경우입니다. 다음 예약 실행이 같은 일을 맡으며, 바로 필요하면 사람이 **Run workflow**로 실행합니다. |
| 모델은 실행됐으나 글을 읽지 못했거나 Issue·PR이 생성되지 않음 | gh-aw 실행의 `agent`, `detection`, `safe_outputs`, `conclusion`을 확인합니다. `DIFC-FILTERED`, `report_incomplete`, `missing_terminal_safe_output`은 그 자체로 사용량 소진을 뜻하지 않습니다. 원문 권한·출력 경로를 확인하거나 수동 대기열에서 처리합니다. |
| **로컬 Qwen lane: 다운로드 실패** | `Chapter maintenance`의 review job에서 `curl` 또는 `sha256sum -c` 단계가 실패한 경우입니다. GitHub Releases(llama.cpp b7760)나 Hugging Face(Qwen3-4B GGUF 고정 리비전)의 일시 장애, 러너의 외부 접속 차단, 파일 교체를 구분합니다. SHA-256 불일치면 재시도하지 말고 고정 값을 확인합니다. 같은 주의 다음 예약 슬롯이 자동으로 다시 시도합니다. |
| **로컬 Qwen lane: 추론 실패** | `incomplete inference`, `citations do not support the proposed edit`, `model omitted verified starter path discrepancy`는 모델 출력이 검증을 통과하지 못했다는 뜻입니다. 결과 artifact가 남지 않으므로 다음 슬롯이나 수동 실행이 같은 입력을 다시 검토합니다. 반복되면 `python3 tools/review_chapter.py --chapter NN --exercise ID --key`로 입력을 확인하고 사람이 해당 실습을 읽습니다. |
| **주간 예약 실행이 없음** | 아래 [예약 실행 확인](#예약-실행-확인)을 봅니다. |

## 비용을 들이지 않고 대기하거나 다시 시작하기

다섯 AI 워크플로(`chapter-review`, `reader-feedback`, `korean-translation`, `maintenance-triage`, `pr-revision`)가 모델 호출 전에 `scripts/review_capacity.py`를 실행합니다. API 키가 없거나 저장소 Actions 변수 `TEXTBOOK_AI_MODE`가 `auto`가 아니면(예: `manual`) 모델 호출 전에 멈추고 작업 요약에 **Manual review available**과 수동 경로를 남깁니다. 이때는 GitHub 실행 이력도 조회하지 않습니다. 기본값은 `auto`입니다.

실행 이력을 읽어 같은 워크플로·커밋에서 최근 24시간 안에 시작한 실패가 있으면 자동 사건은 대기합니다. agent의 러너 준비나 컨테이너 다운로드 단계만 실패한 경우는 보류에서 제외합니다.

자동 실행 상한은 매일 00:00 UTC에 갱신됩니다. AI 단계에 도달한 자동 실행만 셉니다. 사람이 **Run workflow**로 직접 시작한 실행과 사람의 수동 재실행은 상한과 실패 보류에서 제외합니다. 기본 브랜치 push로 시작한 실행은 사람이 push했어도 자동 실행입니다.

| 워크플로 | UTC 하루 자동 상한 | 실행당 주 세션 한도 |
|---|---|---|
| Continuous chapter review | 1 | sonnet · USD 0.50 · 24턴 · 20분 · 50 AIC |
| Continuous reader feedback | 1 | sonnet · USD 0.70 · 35턴 · 20분 · 70 AIC |
| Continuous Korean translation | 1 | sonnet · USD 0.70 · 45턴 · 30분 · 70 AIC |
| Continuous issue and PR triage | 2 | sonnet · USD 0.20 · 16턴 · 10분 · 20 AIC |
| Continuous PR revision | 없음(소유자 요청마다) | sonnet · USD 0.70 · 40턴 · 25분 · 70 AIC |

위협 검사(Haiku)는 실행마다 10 AIC를 더 쓸 수 있습니다. 자동 실행의 하루 합계(실행당 상한 × 하루 횟수)는 280 AIC로 300 이하입니다. 계산은 [예산](maintenance.md#예산)을 봅니다. Actions 사용 시간은 별도입니다.

복구 뒤 관리자는 `TEXTBOOK_AI_MODE`를 `auto`로 되돌리고 필요한 워크플로 하나를 **Run workflow**로 실행할 수 있습니다. 로컬 빌드는 미리보기를 제공할 뿐이며 GitHub의 필수 검사나 공개 사이트 게시 완료를 대신 기록하지 않습니다.

## 예약 실행 확인

GitHub의 `schedule` 이벤트는 부하가 클 때 지연되거나 누락될 수 있습니다. 2026-12-07에는 이 저장소의 `Chapter maintenance`(월 01:17 UTC)와 `Check published textbook revision`(04:17 UTC)이 예정 시각 뒤에도 실행되지 않았고, 같은 계정의 PL 교재 저장소에서도 같은 분의 cron이 7.5–21시간 늦거나 누락됐습니다. 저장소 설정 문제가 아니라 스케줄러 지연으로 판단했습니다. 그래서 주간 검토는 예약 한 번에 의존하지 않습니다.

1. **같은 주의 보조 슬롯.** `Chapter maintenance`는 월 01:17, 월 13:47, 화 06:23 UTC에, `Continuous chapter review`는 월 02:37, 월 15:07, 화 07:53 UTC에 예약합니다. 회전 주는 일요일 00:00 UTC에 시작하므로 월–토 실행은 같은 장과 실습을 고릅니다. 첫 슬롯이 검토를 마치면 뒤 슬롯은 모델을 부르기 전에 끝납니다. 로컬 Qwen lane은 그 주의 실습에 대한 보관 결과(artifact)가 있으면 다운로드부터 건너뛰고, Claude 장 검토는 회전 실행에서 그 주의 장 하나만 후보로 삼아 그 입력이 이미 검토됐으면 다른 장으로 넘어가지 않고 끝납니다.
2. **`chapter: auto` 수동 실행.** 두 워크플로 모두 Run workflow의 기본값이 `auto`이며 예약과 같은 주간 회전을 따릅니다. `Chapter maintenance`는 `rotation_date`(예: `2026-12-07`)로 지난주를 같은 규칙으로 다시 돌릴 수 있습니다. 장을 지정하면 회전과 무관하게 그 장을 검토합니다.
3. **보정기.** **Refresh repository status**의 `reconcile` job(6시간마다 43분, 수동 실행 가능)이 화요일 12:00 UTC(마지막 슬롯 화 07:53과 지연 여유 뒤)까지 그 주에 실제로 검토한 회전 실행(`· auto` 실행 이름, Claude는 `agent` 작업 성공, Qwen은 `review` 작업 성공)이 없으면 `chapter=auto`로 dispatch합니다. 앞선 보정 요청이 검토 없이 끝났으면(예: 용량 보류) 24시간 뒤 다시 요청하며, 한 주에 두 번까지입니다. 장 검토 워크플로는 이 요청 주체 `github-actions[bot]`을 허용합니다. `Chapter maintenance`는 `TOY_JAX_WEEKLY=true`일 때만, Claude 장 검토는 키가 있고 `TEXTBOOK_AI_MODE=auto`일 때만 보정합니다.
4. **닫힌 독자 제안의 후속 복구.** 같은 `reconcile` job이 예약·수동 실행뿐 아니라 상태 갱신을 깨우는 모든 사건에서, 최근 7일 안에 닫힌 독자 제안(`reader proposal`) PR마다 닫힌 지 10분이 지났고 그 뒤 성공했거나 진행 중인 `Recover PR #N follow-up` 실행이 없으면 `reader-feedback-followup.yml`을 `pull_request=N`, `retry_failed=false`, `pr_head=<head 저장소:브랜치>`로 한 번 dispatch합니다. 예약·수동 실행의 복구(`Recover PR #N follow-up`)만 독자 의견 큐를 재개할 수 있고, 다른 사건에서 깨어난 복구는 `resume_queue=false`로 알림만 맞춥니다(`Recover PR #N notice`). 주간 검토 보정(3)도 예약과 수동 실행에서만 요청합니다. PR 신호(`PR activity`)가 오지 않았을 때 알림과 독자 의견 큐 재개를 맞추는 경로입니다. 실패가 3번이면 멈추므로, 그때는 run 로그를 보고 **Reader feedback checks and decisions → Run workflow**의 `pull_request`에 번호를 넣어 직접 실행합니다.
5. **사실 현황판.** [#8](https://github.com/Maokami/lean4-compiler-verification/issues/8)의 자동 현황 댓글에 두 워크플로의 이번 주 실행 여부, 마지막 예약 실행 시각, 누락 표시가 나옵니다.

직접 확인하려면 다음을 실행합니다.

```sh
gh run list -w maintenance.yml -e schedule
gh run list -w chapter-review.lock.yml
```

`RECONCILE_DRY_RUN` 저장소 변수는 설정되어 있지 않습니다. 비어 있으면 예약으로 시작한 보정은 조건을 충족할 때 실제로 dispatch합니다. **Refresh repository status → Run workflow**의 기본값은 `dry_run=true`라서 결정을 요약에만 남깁니다. 모든 보정을 미리보기로 바꾸려면 소유자가 `RECONCILE_DRY_RUN=true`를 설정합니다. 사실 댓글 갱신은 별도 job이므로 미리보기 중에도 실행됩니다.

## 필수 검사 적용

봇이 만든 PR은 일반 `pull_request` CI를 시작하지 않으므로 **Reader feedback checks and decisions**가 PR head를 빌드해 같은 이름의 commit status **Textbook verification**을 기록합니다. 사람 PR에서는 **Verify textbook**의 `Textbook verification` job이 같은 이름의 check를 남깁니다. 이 이름을 `main`의 필수 검사로 지정하는 일은 **그 검사가 `main`에서 한 번 성공한 뒤** 소유자가 Settings → Branches에서 합니다. 그 전에는 필수 검사가 아니며, 이 문서는 그것을 적용됐다고 말하지 않습니다.

## GitHub App 토큰 발급 실패

PR이 생기지 않거나 triage 요청이 중단됐다면 해당 job에서 토큰 발급 단계를 확인합니다. 생략됐다면 variable 또는 secret이 비어 기본 토큰을 사용한 것입니다. 발급 단계가 실패했다면 repository variable `TEXTBOOK_APP_CLIENT_ID`, repository secret `TEXTBOOK_APP_PRIVATE_KEY`의 PEM 본문과 줄바꿈, App의 설치 저장소, 승인된 권한 순으로 확인합니다. **Verify GitHub App identity**가 실패하면 발급된 App의 slug가 `scripts/automation_common.py`의 `APP_SLUG`와 다른 것입니다. 소유자가 만든 App의 slug로 그 상수 하나를 고칩니다. 설정 절차는 [교재 유지보수](maintenance.md#최초-설정-소유자-작업)에 있습니다.
