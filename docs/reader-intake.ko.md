# 교재 사이트 접수 운영

공개 사본 사이트(`https://maokami.github.io/lean4-compiler-verification-public/`)의 독자는 원본 저장소 `Maokami/lean4-compiler-verification`이 private이라 Issue를 직접 열 수 없습니다. `reader-intake/` Worker가 Turnstile 서버 검증을 통과한 의견을 접수 전용 GitHub App 이름으로 원본 저장소에 `textbook feedback` Issue로 등록합니다. 구조와 동작은 PL 교재 #111(`pl-reader-intake`)과 같습니다. 다른 점은 이 문서의 「PL과 다른 점」에 적습니다.

## 접수 흐름

1. 사이트가 Turnstile 토큰과 함께 `POST /submit`을 보냅니다. Worker는 `Origin`, IP당 분당 8회 제한, 본문 32 KiB와 필드 형식, Siteverify(`success`, hostname `maokami.github.io`, action `reader-feedback`)를 차례로 확인합니다.
2. SQLite Durable Object `ReaderIntake`가 요청 ID를 예약하고 전체 접수 한도(분당 5건, UTC 하루 40건)를 셉니다. 같은 ID를 동시에 보내거나 응답을 잃어도 GitHub Issue 쓰기는 한 번만 시작합니다.
3. 공개 사이트의 `<판>/chapter-NN/reader-location.json`을 읽어 제출한 `revision`이 현재 게시 리비전과 같고 `anchor`가 그 장에 있는지 확인합니다. 다르면 GitHub를 호출하지 않고 422로 거절하며, 같은 ID에 거절을 보존합니다.
4. 저장소 하나·Issues 쓰기로 범위를 좁힌 설치 토큰으로 Issue를 만듭니다. GitHub가 앱 작성자·라벨·본문 끝 표식이 맞는 Issue를 돌려줄 때만 접수 번호를 반환합니다.
5. 결과를 확인하지 못하면 HTTP 503 `unknown`입니다. 같은 요청을 `retry: true`로 다시 보내면 확인된 번호를 반환하거나, 최근 Issue 목록에서 같은 표식의 앱 Issue를 찾습니다. 찾지 못해도 두 번째 Issue를 만들지 않습니다.

## 등록되는 Issue

`.github/ISSUE_TEMPLATE/correction.md`의 세 절을 따르고, 자동화가 본문 끝에서 읽는 고정 줄을 붙입니다. 제목은 `[Chapter NN] <독자 제목>`, 라벨은 `textbook feedback`입니다.

```text
## 본문 위치

https://maokami.github.io/lean4-compiler-verification-public/ko/chapter-01/#ch01-s4

> 인용한 원문 (없으면 이 단락 생략)

## 수정 제안과 근거        (질문이면 "## 질문")

독자 본문

## 확인한 커밋

<book-source-commit 40자>

Chapter: 01

Edition: ko

Passage: ch01-s4

Book-Source-Commit: <40자>

Kind: correction

<!-- reader-intake: <43자 base64url> -->
```

본문 끝 검사용 정규식은 `/\n\nChapter: (0[1-6])\n\nEdition: (en|ko)\n\nPassage: (\S+)\n\nBook-Source-Commit: ([a-f0-9]{40})\n\nKind: (question|correction)\n\n<!-- reader-intake: [\w-]{43} -->$/`입니다. 독자 본문이 같은 줄을 흉내 내도 끝의 표식과 앱 작성자로 구별합니다. 접수 봇이 연 Issue는 사람 사건만 깨우는 의견 워크플로를 즉시 실행하지 않으며, 예약·수동 수집에서 검토합니다(PL과 같음).

## PL과 다른 점

| 항목 | PL | 이 교재 |
| --- | --- | --- |
| Worker 이름 | `pl-reader-intake` | `lean4-compiler-reader-intake` |
| 단위 필드 | `session` `01`–`38` | `chapter` `01`–`06` |
| 대상 저장소 | 공개 `Maokami/programming-languages` | private `Maokami/lean4-compiler-verification` |
| 장 주소 | `/programming-languages/[ko/]chapter-NN/` | `/lean4-compiler-verification-public/[ko/]chapter-NN/` |
| 접수 응답 | `{status, number, url}` | `{status, number}`. 독자는 private Issue를 열 수 없으므로 번호만 돌려줍니다. |
| Issue 본문 | 본문·인용·링크 뒤 `Session/Edition/Revision/Kind` | 교정 양식 세 절 뒤 `Chapter/Edition/Passage/Book-Source-Commit/Kind` |
| 제한 이름공간 | `namespace_id = "94"` | `"95"`. 같은 Cloudflare 계정에서 PL과 IP 카운터를 나누지 않습니다. |
| 로컬 출처 | 없음 | `ALLOW_LOCAL_ORIGIN=true`일 때만 `http://localhost:<포트>`·`http://127.0.0.1:<포트>` 출처와 Turnstile hostname `localhost`·`127.0.0.1`을 허용합니다. `wrangler dev`의 `.dev.vars` 전용이며 배포한 Worker에는 설정하지 않습니다. |

## 준비와 전환

소유자 단계입니다. 비밀값은 채팅, Git 저장소, Pages 변수 밖에서 관리합니다.

1. **접수 전용 GitHub App.** GitHub 계정 **Settings → Developer settings → GitHub Apps → New GitHub App**에서 교재 자동화 App(`TEXTBOOK_APP_CLIENT_ID`)과 별개인 앱을 만듭니다. 이름은 예를 들어 `maokami-lean4-reader-intake`(PL은 `maokami-pl-reader-intake`)입니다. **Webhook → Active**를 해제하고 **Repository permissions → Issues → Read & write**만 부여합니다. **Metadata → Read-only**는 자동으로 붙습니다. **Where can this GitHub App be installed? → Only on this account**를 고릅니다. **Install App → Only select repositories**에서 `Maokami/lean4-compiler-verification`에만 설치합니다. 공개 사본 저장소에는 설치하지 않습니다. 설치 설정 URL의 숫자가 installation ID, 앱 설정의 **Client ID**가 client ID, 앱 URL의 마지막 경로가 app slug입니다. **Private keys → Generate a private key**로 전용 키를 발급합니다. [GitHub App 등록](https://docs.github.com/en/apps/creating-github-apps/registering-a-github-app/registering-a-github-app) · [설치 토큰 권한 범위](https://docs.github.com/en/apps/creating-github-apps/authenticating-with-a-github-app/authenticating-as-a-github-app-installation)
2. **Turnstile.** Cloudflare **Turnstile → Add widget**에서 **Managed**를 고르고 **Hostname Management**에 `maokami.github.io`만 추가합니다. **Pre-clearance**는 끕니다. PL 위젯과 hostname이 같아도 키를 나누도록 새 위젯을 만듭니다. **Site Key**는 Pages 변수로 공개하고 **Secret Key**는 Worker 비밀값으로만 등록합니다. [Turnstile 위젯 설정](https://developers.cloudflare.com/turnstile/get-started/widget-management/dashboard/)
3. **Worker와 Durable Object 배포.** Cloudflare **Compute → Workers & Pages**에서 대상 계정의 **Workers Free**를 확인합니다. 처음 쓰는 계정이면 **Workers & Pages → Your subdomain**에서 `workers.dev` 이름을 등록합니다(PL과 같은 계정이면 이미 있습니다). 검토를 마친 커밋에서 배포합니다. 첫 배포가 `[[migrations]] tag = "v1"`의 `new_sqlite_classes = ["ReaderIntake"]`로 SQLite Durable Object를 만들고, `INTAKE_RATE` 제한 binding을 붙입니다. [Wrangler 배포](https://developers.cloudflare.com/workers/wrangler/commands/#deploy) · [workers.dev](https://developers.cloudflare.com/workers/configuration/routing/workers-dev/)

   ```sh
   cd reader-intake
   npx --yes wrangler@4.171.0 login
   npx --yes wrangler@4.171.0 deploy
   ```

   엔드포인트는 `https://lean4-compiler-reader-intake.<계정 서브도메인>.workers.dev/submit`입니다.
4. **Worker 변수와 비밀값.** **Workers & Pages → lean4-compiler-reader-intake → Settings → Variables and Secrets**에 `GITHUB_APP_CLIENT_ID`, `GITHUB_INSTALLATION_ID`, `GITHUB_APP_SLUG`를 **Text**로, `TURNSTILE_SECRET`, `GITHUB_APP_PRIVATE_KEY`를 **Secret**으로 등록합니다. CLI로는 `npx --yes wrangler@4.171.0 secret put TURNSTILE_SECRET`, `... secret put GITHUB_APP_PRIVATE_KEY`입니다. `wrangler.toml`의 `keep_vars = true`가 대시보드 값을 재배포 때 보존합니다. GitHub 키가 `BEGIN RSA PRIVATE KEY` 형식이면 소유자 기기에서 `umask 077` 후 `openssl pkcs8 -topk8 -nocrypt -in downloaded.pem -out reader-app.pkcs8.pem`으로 바꿔 입력합니다. Worker는 `BEGIN PRIVATE KEY`(PKCS#8)만 받습니다. [Workers Secrets](https://developers.cloudflare.com/workers/configuration/secrets/)
5. **비공개 합성 접수.** 사이트 연결(아래)이 병합되고 Pages가 다시 게시된 뒤, `release.json`의 `source_commit`과 `chapter-01/reader-location.json`의 `revision`이 같은 SHA인지 확인합니다. 공개 활성화 변수는 아직 비워 둡니다. 담당자가 Chrome DevTools **Network → Override content**로 게시된 장 HTML을 자기 브라우저에서만 덮어써 아래 두 data 속성을 넣고 새로고침합니다. `[Synthetic]` 제목으로 제출해 접수 번호, 원본 저장소 Issue의 앱 작성자·라벨·장·판·문단 링크·커밋을 확인합니다. 합성 Issue는 예약 검토 전에 닫고 Overrides를 끕니다.
6. **공개 전환.** 원본 저장소 `Maokami/lean4-compiler-verification`의 **Settings → Secrets and variables → Actions → Variables**에 `READER_INTAKE_ENDPOINT`와 `READER_INTAKE_SITEKEY`를 모두 설정하고 Pages 게시 워크플로를 `main`에서 다시 실행합니다. 공개 사이트의 영어·한국어판과 모바일에서 합성 접수를 한 번씩 실행해 같은 창의 접수 번호와 중복 없는 Issue를 확인한 뒤 닫습니다.

공개 폼을 중단하려면 두 Pages 변수를 지우고 다시 게시합니다. 이미 열린 탭이 결과를 재확인할 수 있도록 Worker와 Durable Object는 남깁니다. 결과 불명이 남으면 운영자가 앱 작성자·제목·시각으로 Issue 목록을 확인합니다.

## 무료 한도

PL 문서의 표와 같은 구성입니다. 정상 접수 한 건은 Worker 요청 1회(CORS 캐시 미적중 시 OPTIONS 1회 추가), Siteverify 1회, Durable Object 요청 1회, 원문 위치 조회 1회, GitHub 설치 토큰 발급 1회와 Issue 쓰기 1회입니다. 결과 불명 재확인은 토큰 발급과 Issue 목록 조회 각 1회이며 하루 120회로 묶습니다. GitHub 호출은 하루 최대 약 320회로 설치 토큰 한도(5,000회/시간)와 콘텐츠 생성 보조 한도(80회/분, 500회/시간) 아래입니다. Workers Free(100,000 요청/일, 10 ms CPU/호출), Durable Objects Free(100,000 요청/일, SQLite 5 GB), Turnstile Free(위젯 20개/계정) 안에서 PL과 한 계정을 함께 써도 여유가 큽니다. 실제 계정 사용량·CPU는 미측정이며 **Workers & Pages → Metrics**, **Durable Objects**, **Turnstile Analytics**에서 확인합니다. SQLite에는 요청 ID, 내용 해시, 첫 처리 시각, Issue 번호 또는 위치 거절 상태만 남깁니다.

## 검증

- `node --test tests/reader-intake.test.mjs`: 외부 호출 없이 Turnstile·Pages·GitHub를 대체 응답으로 둡니다. Node 22.13 이상이 필요합니다(`node:sqlite`).
- `cd reader-intake && npx --yes wrangler@4.171.0 deploy --dry-run --outdir <임시 디렉터리>`: 배포 없이 번들과 binding을 확인합니다.

## 사이트 연결

사이트 빌더·`verso/static/feedback.js`·Pages 워크플로 담당이 연결할 계약입니다. Worker는 아래와 다른 요청을 400 또는 403으로 거절합니다.

**빌드 입력.** Pages 빌드 단계가 원본 저장소 변수 `READER_INTAKE_ENDPOINT`와 `READER_INTAKE_SITEKEY`를 환경 변수로 읽습니다(PL `pages.yml`과 같은 이름). 둘 중 하나라도 비면 접수 UI를 넣지 않고 기존 초안 복사 경로를 유지합니다. 값이 있으면 엔드포인트는 `^https://lean4-compiler-reader-intake\.[a-z0-9-]+\.workers\.dev/submit$`, 사이트 키는 `^[A-Za-z0-9_-]{10,100}$`에 맞지 않을 때 빌드를 실패시킵니다. 장 페이지의 의견 영역에 `data-intake-endpoint`, `data-intake-sitekey`, `data-chapter="NN"`, `data-revision="<book-source-commit>"`를 넣습니다.

**원문 위치 목록.** 게시하는 각 장 페이지(`chapter-NN/index.html`, `ko/chapter-NN/index.html`) 옆에 `reader-location.json`을 씁니다. 내용은 `{"revision": "<book-source-commit 40자>", "anchors": [<본문의 id 목록>]}`이고 `revision`은 `release.json`의 `source_commit`, `<meta name="book-source-commit">`와 같은 값입니다. `anchors`에는 독자가 고를 수 있는 모든 위치(장·절 제목 `h1`–`h3`의 `id`, 문단 주소 `id`)를 넣습니다. 번역 대기 페이지처럼 본문이 없는 장에는 쓰지 않습니다. 파일이 없으면 Worker가 위치 거절(422)로 처리합니다.

**Turnstile.** 작성 창을 열 때 `https://challenges.cloudflare.com/turnstile/v0/api.js?render=explicit`를 불러와 `turnstile.render(el, {sitekey, action: 'reader-feedback', language: 'ko' 또는 'en', callback, 'expired-callback', 'error-callback'})`로 위젯을 그립니다. `action`은 반드시 `reader-feedback`입니다. 토큰은 한 번만 쓰므로 전송 직전에 꺼내 비우고, 응답 뒤 `turnstile.reset(widget)`으로 새 토큰을 받습니다. 토큰이 없으면 제출 버튼을 끕니다.

**요청.** `fetch(endpoint, {method: 'POST', credentials: 'omit', redirect: 'error', headers: {'Content-Type': 'application/json'}, signal: AbortSignal.timeout(22000), body})`. `Content-Type`은 정확히 `application/json`이어야 합니다. 본문 JSON 필드는 다음과 같습니다.

| 필드 | 값 |
| --- | --- |
| `id` | `crypto.randomUUID()`. 첫 시도에서 만들고 결과가 확정될 때까지 초안과 함께 `sessionStorage`에 보존해 재확인에 그대로 씁니다. |
| `mode` | `"correction"` 또는 `"question"` |
| `edition` | `"en"` 또는 `"ko"` (페이지 판) |
| `chapter` | `"01"`–`"06"` |
| `anchor` | 선택한 문단·절의 `id`(공백·`<`·`>` 없음, 240자 이하). 그 판의 `reader-location.json`에 있어야 합니다. |
| `revision` | 페이지의 `data-revision`(book-source-commit 40자 소문자 16진) |
| `title` | 한 줄, 앞뒤 공백 제거 후 1–120자(코드 포인트) |
| `text` | 앞뒤 공백 제거 후 비어 있지 않음, 4,000자 이하 |
| `quote` | 인용한 원문, 1,500자 이하. 없으면 `""` |
| `consent` | `true`. 독자가 “작성한 내용과 문단 링크가 교재 관리자에게 원본 저장소 Issue로 전달되며 접수 후에는 관리자만 수정할 수 있다”는 안내에 체크했을 때만 보냅니다. |
| `token` | Turnstile 토큰 |
| `retry` | 앞선 시도가 결과 불명이었으면 `true`, 아니면 `false` |

`id`가 같으면 `token`·`retry`를 뺀 나머지 필드가 첫 시도와 같아야 합니다. 다르면 409입니다.

**응답 처리.** 본문은 항상 JSON입니다.

| HTTP | 본문 | 사이트 동작 |
| --- | --- | --- |
| 200 | `{"status":"received","number":N}` | 접수 완료. “접수 번호 #N”을 표시하고 초안과 `id`를 지웁니다. 원본 저장소는 private이므로 Issue 링크를 만들지 않습니다. |
| 422 | `{"status":"not_sent","reason":"location"}` | 전송되지 않음. `id`를 버리고 동의 체크를 풉니다. 초안의 `revision`이 현재 페이지와 다르면 현재 문단·인용을 다시 고르게 하고, 같으면 장을 새로고침하라고 안내합니다. |
| 429 | `{"status":"not_sent","reason":"limit"}` 또는 `{"status":"blocked"}` | 첫 시도라면 전송되지 않음. 접수 한도 안내 후 `id`를 버립니다. |
| 400·403·405 또는 그 밖의 503 `not_sent`/`blocked` | `{"status":"blocked"}`, `{"status":"not_sent","reason":...}` | 첫 시도라면 전송되지 않음. 초안을 남기고 `id`를 버린 뒤 다시 확인하게 합니다. |
| 409 | `{"status":"conflict"}` | 같은 `id`로 다른 내용을 보냈습니다. 결과 불명과 같이 다룹니다. |
| 503 | `{"status":"unknown"}` | 결과 불명. 편집을 잠그고 같은 `id`와 내용으로 `retry: true` 재확인 버튼만 제공합니다. |
| 네트워크 오류·시간 초과·JSON 아님 | — | 결과 불명과 같이 다룹니다. |

재확인(`retry: true`) 중에는 200과 422 외의 응답을 모두 결과 불명으로 유지합니다. 오프라인이면 보내지 않습니다. 초안을 `sessionStorage`에 저장하지 못하면 재확인을 보장할 수 없으므로 보내지 않습니다. PL `verso/static/composer.js`의 `prepareChallenge()`와 `send()`가 같은 계약의 참고 구현이며, 차이는 `session` 대신 `chapter`를 보내고 `reply.url` 대신 번호만 검사한다는 점입니다.
