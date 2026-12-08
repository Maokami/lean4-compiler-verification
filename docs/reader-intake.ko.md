# 사이트 독자 접수

사이트 접수는 GitHub 계정이 없는 독자도 장 페이지에서 의견을 보낼 수 있게 한다(저장소는 2026-12-08부터 public이라 계정이 있는 독자는 Issue 양식과 Discussions를 직접 쓸 수 있다). 이 교재는 새 Worker를 두지 않고 PL 교재의 접수 Worker `pl-reader-intake`, 같은 Turnstile 위젯, 접수 전용 앱 `maokami-pl-reader-intake`를 함께 쓴다. Worker 코드와 운영 문서는 PL 저장소 `reader-intake/worker.mjs`와 [`docs/reader-intake.ko.md`](https://github.com/Maokami/programming-languages/blob/curriculum-v1.2/docs/reader-intake.ko.md) 「다른 교재와 공유」 절이 원본이다. 이 교재를 공유 목록 `BOOKS`에 넣은 변경은 Maokami/programming-languages#116이다.

## 흐름

1. 장 페이지의 의견 창이 Turnstile(action `reader-feedback`)을 통과한 뒤 `READER_INTAKE_ENDPOINT`로 POST한다. 요청은 `book: "lean4-compiler-verification"`, `mode`(`correction` 또는 `question`), `chapter`(01–06), `edition`, `anchor`(문단·절 ID), `revision`(`book-source-commit`), `title`, `text`, `quote`, `consent`, `id`, `token`, `retry`를 담는다.
2. Worker는 공개 사이트의 `chapter-NN/reader-location.json`(한국어판은 `ko/chapter-NN/…`)에서 `revision`과 `anchor`를 확인한다. 빌드가 장마다 이 파일을 쓴다.
3. 접수 앱의 설치 토큰을 이 저장소와 Issues 권한으로만 발급해 `textbook feedback` 라벨 Issue를 만든다. 제목은 `[Chapter NN] …`이다. 본문은 PL Worker가 `correction.md`를 읽지 않고 직접 만든다(`format: 'correction-template'`). `## 본문 위치`(장 주소와 인용), `## 수정 제안과 근거`(질문이면 `## 질문`), `## 확인한 커밋` 세 절 뒤에 `Chapter`, `Edition`, `Passage`, `Book-Source-Commit`, `Kind` 줄이 붙는다. 이 세 절은 예전 한국어 정정 양식의 모양이고, 지금 이슈 양식(`.github/ISSUE_TEMPLATE/correction.md`, 템플릿 v0.3.0의 영어 필드)과는 다르다. 자동 검토는 끝의 고정 줄만 읽으므로 양식 모양과 상관없이 동작한다. 독자에게는 접수 번호만 돌려준다.
4. `scripts/reader_feedback.py`가 작성자 `maokami-pl-reader-intake[bot]`의 생성 사건을 받아 독자 의견 검토를 시작한다.

교재마다 Durable Object가 따로라 PL과 접수 기록·분당·일일 상한이 섞이지 않는다.

## 켜는 순서 (소유자 작업)

1. GitHub **Settings → Applications → maokami-pl-reader-intake → Configure → Repository access**에 `Maokami/lean4-compiler-verification`을 추가한다.
2. Maokami/programming-languages#116을 병합하고 PL 저장소에서 `cd reader-intake && npx --yes wrangler@4.171.0 deploy`로 다시 배포한다. 새 비밀값, Durable Object migration, Turnstile 호스트 추가는 필요 없다(두 사이트 모두 `maokami.github.io`).
3. 이 저장소의 Actions 변수 `READER_INTAKE_ENDPOINT`, `READER_INTAKE_SITEKEY`에 PL 저장소와 같은 값을 넣는다. `main`의 다음 빌드가 공개판을 다시 게시하면 의견 창에 접수 버튼이 생긴다. 1–2단계 전에 3단계를 하면 Worker가 이 교재 요청을 거절하므로 순서를 지킨다.
4. 공개판 한 장에서 `[Synthetic]` 제목으로 접수해 Issue 번호·작성자·라벨·본문 끝 줄을 확인하고 그 Issue를 닫는다.

변수 둘 중 하나라도 비어 있으면 빌드는 접수 UI를 넣지 않고 초안 복사만 제공한다. 엔드포인트는 `https://pl-reader-intake.<계정>.workers.dev/submit` 형식이어야 하며 다르면 빌드가 실패한다. 접수를 끄려면 두 변수를 지우고 다시 게시한다.

**합성 접수와 질문.** 4단계처럼 제목이 `[Synthetic]`으로 시작하는(Worker가 붙이는 `[Chapter NN] ` 뒤 포함) 접수는 `scripts/reader_feedback.py`가 즉시 검토와 예약 수집 모두에서 제외하므로 유료 검토를 시작하지 않는다. 확인이 끝나면 닫는다. 장 끝 「질문과 의견」 영역은 정정(`mode: correction`)과 질문(`mode: question`)을 같은 Worker로 보낸다. Worker는 둘 다 `textbook feedback` 라벨 Issue로 만들고 본문에 `Kind:` 줄을 남긴다. 질문(`Kind: question`)은 관리자 답변을 기다리는 Issue이므로 `scripts/reader_feedback.py`가 정정 검토 대상에서 뺀다. 저장소는 2026-12-08부터 public이고 Discussions가 켜져 있다. GitHub 계정이 있는 독자는 Q&A 범주에 직접 질문할 수 있고, 장 페이지의 「독자 질문과 토론」이 그 장의 Q&A 질문과 giscus 장 토론을 보여 준다. 사이트 접수로 보낸 질문은 지금처럼 Issue로 남는다.
