# 교재 유지보수

이 문서는 교재 저장소의 자동화 전체를 한곳에 모은다. 각 기능의 자세한 운영은 링크한 문서에 있다. 워크플로는 `main`에 병합된 뒤에만 활성이다. 새 워크플로 파일의 **Run workflow**(workflow_dispatch)도 파일이 기본 브랜치에 있어야 나타난다.

## 자동화 지도

| 워크플로 | 시작 | 하는 일과 출력 | 한도 |
|---|---|---|---|
| **Verify textbook** (`book.yml`) | push, PR, 수동 | 필수 검사 이름 `Textbook verification`인 검증 job과 공개 사본 게시 | – |
| **Chapter maintenance** (`maintenance.yml`) | 월 01:17·월 13:47·화 06:23 UTC, 수동(`chapter=auto` 기본) | 로컬 Qwen3-4B로 실습 하나를 검토하고 `review.json` artifact(90일)를 남긴다. 아래 절 | API 비용 없음 · 최대 70분 |
| **Continuous chapter review** (`chapter-review.md`) | 월 02:37·월 15:07·화 07:53 UTC, `main`의 장·실습 push, 수동 | Claude가 한 장을 검토해 finding이 있으면 `[Chapter review]` Issue 하나. [장 검토 AI](chapter-review.ko.md) | sonnet USD 1.00/24턴/20분/60 AIC · 하루 자동 2회 |
| **Continuous reader feedback** (`reader-feedback.md`) | `textbook feedback` Issue·사람 댓글, 매일 예약, 수동 | 수정 PR `[Reader feedback]` 하나. [독자 의견 유지보수](feedback-maintenance.ko.md) | sonnet USD 2.00/35턴/20분/100 AIC · 하루 자동 3회 |
| **Reader feedback checks and decisions** (`reader-feedback-followup.yml`) | 봇 PR 사건 | 봇 PR head를 PR CI와 같은 `sh tools/ci_verify.sh`(전체 검사, 공개판, 실습 ZIP 빌드, 브라우저 검사)로 검증해 commit status `Textbook verification` 기록, 원 Issue 알림 | AI 없음 |
| **Continuous Korean translation** (`korean-translation.md`) | 영어 장·용어 push, 매일 예약, 수동 | 한 장의 draft PR `[Korean translation]`. [한국어판 갱신](korean-translation.ko.md) | sonnet USD 2.00/45턴/30분/100 AIC · 하루 자동 3회 |
| **Continuous PR revision** (`pr-revision.md`) | 소유자의 `/revise` 댓글, 현재 head의 Request changes | 같은 PR에 커밋 하나와 댓글 하나. [PR 보완 요청](pr-revisions.ko.md) | sonnet USD 2.00/40턴/25분/100 AIC · 요청마다 |
| **Continuous issue and PR triage** (`maintenance-triage.md`) | 사람의 Issue·댓글·PR 사건, 수동 | #8 본문 교체. [Issue·PR 정리 현황](maintenance-triage.ko.md) | sonnet USD 0.50/16턴/10분/50 AIC · 하루 자동 4회 |
| **Queue maintenance after PR changes** (`maintenance-dispatch.yml`) | 사람의 PR 열기·닫기·상태 변경 | triage dispatch | AI 없음 |
| **Verify maintenance dashboard publication** (`maintenance-publication.yml`) | AI 워크플로 완료 | triage가 실제로 #8을 갱신했는지 확인, 실패 시 복구 안내 | AI 없음 |
| **Refresh repository status** (`maintenance-status.yml`) | Issue·PR 사건, 워크플로 완료, 6시간마다, 수동 | #8의 사실 댓글 갱신, 주간 검토 누락 보정 | AI 없음 |
| **Check published textbook revision** (`pages-audit.yml`) | 매일 04:17 UTC, 수동 | 공개 사본과 `main` 대조 | AI 없음 |

AI 워크플로는 모두 GitHub Agentic Workflows(gh-aw) v1.2.2의 Markdown 원본(`.github/workflows/*.md`)과 컴파일된 `.lock.yml`이다. 신뢰된 기본 브랜치 Python 수집 단계 → 읽기 전용 Claude → Haiku 위협 검사 → 허용 경로·크기를 검사하는 쓰기 단계로 나뉜다. AI는 병합, 닫기, 라벨 변경, 승인을 할 수 없다. 키가 없으면 모든 AI 워크플로가 모델 호출 전에 멈추고 수동 경로를 요약에 남긴다. [자동 검토가 멈췄을 때](review-recovery.ko.md)

`.md`를 고치면 lock을 다시 만든다. lock 일치는 `python3 scripts/check_workflow_locks.py`가 검사한다.

```sh
gh extension install github/gh-aw --pin v1.2.2
gh aw compile --no-check-update
python3 scripts/check_workflow_locks.py
```

## 로컬 Qwen 장 검토 (Chapter maintenance)

한 번에 한 장의 실습 하나를 검토한다. 근거는 Verso 원고에서 고른다. 선택한 실습의 영어·한국어 실습 절(문제 문장, 단계별 힌트, `cp -n`·검사 명령)과 장 끝 풀이 절(```` ```lean -keep ```` 블록), 그리고 `pilot/exercises/NN/ID.lean` 시작 파일과 `pilot/checks/NN/ID.lean` 검사 파일이다. 숨은 설정 블록(```` ```lean -show ````)과 다른 실습의 절은 넣지 않는다.

결정적 검사가 먼저 돈다.

- 두 원고의 `cp -n 원본 대상` 줄에서 원본 인자가 실제 시작 파일 경로(`pilot/` 기준)와 같은지 본다. `./exercises/…`와 `exercises/…`는 같다. 틀리면 모델이 그 수정을 빠뜨릴 수 없다(`basis: starter_path_check`).
- 시작 파일과 풀이 블록의 `def`/`theorem` 이름이 다르고 검사 파일이 풀이 쪽 이름을 실제 식별자로 쓰면 이름 수정 후보를 만든다. 줄 주석, 중첩 블록 주석, 문자열 안의 이름은 근거에서 뺀다.
- 정렬된 영·한 블록에서 인라인 코드와 행렬 모양(`2×3`)이 하나씩만 다르면, 또는 코드 블록의 한 줄만 다르면 교체 후보를 만든다. 한글이 든 자리표시자(`Copy-Item 원본 사본`)는 번역이므로 후보가 아니다.

후보가 없으면 각 언어의 실습 문장·힌트·명령·풀이와 Lean 선언을 발췌해 모델이 직접 검토한다. 출력 `review.json`의 `status`는 `no_findings` 또는 `needs_human_review`이고, finding마다 SHA·실습·두 인용·교체 전후 문구·`verification` 셸 명령이 있다. `verification`은 저장소 루트에서 수정 후 실행하며 종료 코드 0이면 인용한 근거와 수정된 줄이 맞는다는 뜻이다. `model_note`는 모델의 설명일 뿐 적용·검증 기록이 아니다. 의미상의 타당성은 사람이 두 문맥을 읽고 판단한다.

runner는 llama.cpp b7760과 공개 Qwen3-4B GGUF를 받아 SHA-256을 확인하고 loopback에서 추론한다. 원고를 모델 서비스로 보내지 않는다. 새 입력마다 약 2.52 GB 다운로드와 private runner 시간이 든다.

### 회전과 예약 누락 대비

- 회전 주는 일요일 00:00 UTC에 시작한다. 주 번호가 장(6주에 여섯 장)과 실습(같은 장을 다시 방문할 때 다음 실습)을 정한다. 실습이 가장 많은 장을 다섯 번 방문하는 30주 안에 19개 실습을 모두 고른다.
- 예약은 같은 주에 세 슬롯(월 01:17, 월 13:47, 화 06:23 UTC)이다. 예약 실행은 지연되거나 누락될 수 있다. 같은 주의 모든 슬롯은 같은 실습을 고르고, 그 주에 그 실습의 보관 결과가 이미 있거나 같은 입력 키의 결과가 있으면 다운로드부터 건너뛴다. 같은 입력은 concurrency 그룹 `textbook-<키>`로 직렬화한다.
- 수동 실행의 `chapter` 기본값은 `auto`이고 예약과 같은 회전을 따른다. 실행의 최초 생성 시각이 주를 정하므로 재실행도 같은 자료를 검토한다. 지난주를 다시 돌리려면 `rotation_date`에 그 주의 날짜를 준다.
- 화요일 12:00 UTC까지 그 주에 실제로 검토한 회전 실행이 없으면 **Refresh repository status**의 보정기가 `chapter=auto`로 dispatch한다(검토 없이 끝난 요청은 24시간 뒤 재요청, 주 2회까지). #8 사실 댓글에 이번 주 실행 여부와 누락이 표시된다. [예약 실행 확인](review-recovery.ko.md#예약-실행-확인)
- 장의 영어 원고가 아직 없으면 모델을 받지 않고 요약에 이유만 남긴다.

### 수동 실행 예

```sh
gh workflow run maintenance.yml --ref main                       # 이번 주 회전(chapter=auto)
gh workflow run maintenance.yml --ref main -f rotation_date=2026-12-07
gh workflow run maintenance.yml --ref main -f chapter=05 -f exercise=C05-TRANSFER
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
| Secret | `COPILOT_GITHUB_TOKEN` | lock이 참조하지만 Claude 엔진에는 필요 없음 | 등록하지 않는다 |
| Label | `textbook feedback`, `reader proposal`, `chapter review`, `translation: retry` | 수집과 결정 기록의 키 | 생성됨 |
| Issue | #8 `[Maintenance] 교재 운영 현황` | 상태판. 번호와 제목이 코드에 고정됨(`scripts/automation_common.py`) | 생성됨. 제목을 바꾸면 상태판 쓰기가 실패한다 |
| Branch protection | `main`의 필수 검사 `Textbook verification` | 병합 관문 | **`Textbook verification`이 `main`에서 한 번 성공한 뒤** 소유자가 Settings → Branches에서 지정한다. 그 전에는 필수 검사가 아니다 |
| 결제 | private 저장소의 Actions 분, Claude API 월 예산 | | 아래 예산 절 |

### GitHub App 설정 (선택)

교재마다 App을 만들지 않고 PL 교재의 `maokami-pl-textbook`(Contents·Pull requests·Actions 읽기·쓰기, Webhook 없음)을 함께 쓴다. App이 만든 PR은 일반 PR CI를 시작하고, App이 push한 병합은 다음 워크플로를 시작한다. 모든 토큰 발급은 `owner: ${{ github.repository_owner }}`, `repositories: ${{ github.event.repository.name }}`로 이 저장소 하나에만 쓸 수 있게 좁힌다(`maintenance-dispatch.yml`, gh-aw safe outputs). 코드의 slug는 `scripts/automation_common.py`의 `APP_SLUG`와 `korean-translation.md`의 `bots:`이고, plain YAML job은 발급된 slug를 `python3 scripts/automation_common.py --check-app-slug`로 대조한다.

1. GitHub **Settings → Applications → maokami-pl-textbook → Configure → Repository access**에 이 저장소를 추가한다(installation과 client ID는 그대로).
2. 변수 `TEXTBOOK_APP_CLIENT_ID`는 PL과 같은 값으로 설정돼 있다.
3. 개인 계정에는 계정 수준 Actions 비밀값이 없으므로 private key는 저장소마다 등록한다. PL에 등록한 PEM 파일이 있으면 `gh secret set TEXTBOOK_APP_PRIVATE_KEY -R Maokami/lean4-compiler-verification < key.pem` 한 줄이다. 파일이 없으면 App 설정 **Private keys → Generate a private key**로 새 키를 받아 같은 명령으로 등록하고 파일을 지운다. 새 키를 만들어도 PL에 등록된 기존 키는 계속 유효하다.

1단계 전에 2–3단계 값이 모두 있으면 토큰 발급이 실패하므로, 저장소 추가를 먼저 한다.

App 변수나 키가 비어 있으면 gh-aw의 `github-app … ignore-if-missing: true`와 각 job의 조건으로 기본 토큰을 쓴다. 이때 Actions가 PR을 만들려면 Settings → Actions → General의 “Allow GitHub Actions to create and approve pull requests”가 필요하다(현재 꺼짐). App을 쓰면 꺼 둔 채로 둘 수 있다.

## 예산

PL 교재의 방식대로 비용을 네 겹으로 묶고, 소유자가 정한 하루 300 AIC(USD 3)를 저장소 전체 상한으로 보장하는 관문을 더한다.

1. 실행당 주 세션 한도 `--max-budget-usd`(0.50–2.00)
2. `max-turns`와 `timeout-minutes`
3. gh-aw `max-ai-credits`(실행당)와 gh-aw의 일일 관문. gh-aw 관문은 워크플로마다 따로 지난 24시간 사용량을 세고 수동 실행은 건너뛰므로 저장소 합계를 보장하지 못한다.
4. **저장소 일일 크레딧 장부** (`scripts/review_capacity.py --claim/--admit`): 수집 단계가 할 일을 찾은 시도만 `ai-budget-claim-<run>-<attempt>-<워크플로>-<크레딧>` artifact로 요청을 남긴다. 크레딧은 그 워크플로의 agent `max-ai-credits`와 위협 검사 `max-ai-credits`(20, gh-aw 기본 400 대신 소스에 고정)의 합이다(장 검토 80, 독자 의견·번역·`/revise` 120, triage 70). 요청 뒤 20초를 기다려 동시에 올라온 요청이 보이게 한 다음, 지난 24시간의 요청을 생성 순서로 늘어놓고 자기보다 앞선 요청 중 아직 진행 중이거나 모델을 시작한 것과 자기 몫을 더해 `GH_AW_DEFAULT_MAX_DAILY_AI_CREDITS`(300) 이내일 때만 승인한다. 같은 run의 앞선 시도도 각자 요청으로 남는다. 모델을 시작하지 않고 끝난 시도의 요청은 해제된다. 그래서 동시에 기다리는 요청 중 가장 먼저 온 것부터 들어가고, 승인된 합계는 300을 넘지 않는다. 사람의 Run workflow와 `/revise`도 같은 장부를 지난다. 요청 artifact가 20초 안에 보이지 않는 등 GitHub 지연이 크면 순서 판단이 늦게 보일 수 있으니, 이 경우 그 실행은 모델을 부르지 않고 보류된다. 실제 사용량이 아니라 상한으로 잡으므로 보수적이며, 더 쓰려면 소유자가 변수를 올린다.
5. `scripts/review_capacity.py`의 UTC 하루 자동 실행 상한(장 검토 2, 독자 의견 3, 번역 3, triage 4). 사람의 Run workflow와 재실행은 이 횟수 상한에서만 제외

주 세션 한도는 위협 검사(Haiku)와 Actions 사용 시간을 포함한 총비용 상한이 아니다. PL 교재의 실측(2026-11-26–12-03, 주 USD 45.50, 그중 자동 사건 triage가 78%)을 바탕으로 이 교재는 triage를 사람의 사건으로만 시작한다. 처음 2주 동안 각 실행 로그의 `AI Credits:` 줄을 모아 실제 비용을 확인하고 월 예산과 위 상한을 조정한다.

private 저장소이므로 GitHub 호스팅 러너 시간이 계정의 월 포함 분에서 차감된다. gh-aw 실행 하나는 job 다섯 개가 각각 분 단위로 올림 계산되고, 모델을 부르지 않고 끝나는 실행도 pre_activation과 conclusion에 몇 분이 든다. 로컬 Qwen lane은 새 입력마다 최대 70분이다. 상태판 갱신은 6시간마다로 줄였다. [Billing](https://github.com/settings/billing)에서 사용량을 확인한다.

## 병합 뒤에만 확인할 수 있는 것

- 새 워크플로의 Run workflow 버튼과 dispatch(파일이 `main`에 있어야 한다)
- 각 AI 워크플로의 끝에서 끝까지 실행. `ANTHROPIC_API_KEY` 등록 전에는 수동 경로 요약만 확인할 수 있다. 독자 의견은 `smoke_test` dispatch로 PR 생성과 `Textbook verification` 상태까지 먼저 확인한다
- 예약 슬롯의 실제 실행과 보정기의 dispatch
- `Textbook verification`의 `main` 성공 뒤 필수 검사 지정
