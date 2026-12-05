# Lean 4로 만드는 Toy JAX · An expression compiler

[한국어·영어 교재와 장별 실습 / Read chapters 1–6 and try the exercises](pilot/README.md)

Lean 4.36.0에서 행렬, 텐서 식, 귀납, 이중 전치 제거, 스택 VM을 거쳐 식 컴파일러의 정확성을 증명한다. 한영 HTML은 `pilot/render/`에서 로컬로 열 수 있다.

## 판본과 검증

`textbook-template` v0.2.0 (`a74e6fea649fe1ba2fbbfb9424d6dbf2ba033945`)의 `release.py init`과 `static-pages` 프로필로 생성했다. 생성 답은 `.copier-answers.yml`, 관리 파일의 SHA-256과 모드는 `.github/template-manifest.json`에 있다. 교재 소유 빌드와 워크플로는 아래의 비공개 검증 경로를 사용한다.

`lean4-compiler-pilot`의 `6fcb42586f558e386cbdce9aff163f9da0dea553`에서 `pilot/` 경로 그대로 1–6장의 Lean 파일, 실습·풀이·검사, 한영 원고·힌트·렌더, 기대 출력을 이관했다. elan과 Python 3이 있는 checkout에서 실행한다.

```sh
python3 .github/check_template_drift.py --strict
sh pilot/verify.sh
```

전체 검증은 고정 Lean 빌드, 13개 풀이, 독자 제출의 성공·실패 사례, 정리 공리 의존성, 양 언어의 인용 순서를 검사한다. 누적 렌더가 보관된 HTML 12개와 바이트 단위로 같은지 확인하고, 변이 후보가 기존 결과를 덮어쓰거나 새 결과를 남기면 실패한다. 정상 후보만 따로 만들려면 `python3 pilot/build_book.py --out site`를 새 출력 경로에서 실행한다.

## 교재 유지보수 AI

수동 pilot은 한 장의 한영 본문·힌트, Lean 선언, 실습·정답·검사를 읽는다. 매주 월요일 01:17 UTC에는 6주 주기로 한 장씩 검토한다. runner가 공개 Qwen3-4B GGUF와 llama.cpp b7760 바이너리를 내려받아 SHA-256을 확인하고 loopback에서 추론한다. 비공개 원고를 모델 서비스로 보내지 않는다. runner 시간과 약 2.5 GB 다운로드가 필요하다. 모델 API 키, GitHub App, 배포 권한은 필요하지 않다.

1. 독립 리뷰와 초기 push 승인 후 `main`에서 **Verify textbook** 성공을 확인한다. Actions가 활성화되고 GitHub-hosted Linux x64 runner와 공개 GitHub Releases·Hugging Face 다운로드가 허용되어야 한다. 워크플로 권한은 `contents: read`와 artifact 조회용 `actions: read`다.
2. Actions → **Chapter maintenance** → **Run workflow**에서 `main`, `01`을 선택한다. CLI에서는 `gh workflow run maintenance.yml --ref main -f chapter=01`이다. 완료된 run의 `review-01-…` artifact에서 `review.json`을 열어 SHA, 인용 두 곳의 파일·줄·원문, 제안과 확인 방법을 대조한다. 근거가 부족하면 findings는 빈 배열이다. 모델 제안은 사람이 검토한다.
3. 같은 입력을 다시 실행하면 요약에 기존 artifact 수가 표시되고 모델 호출을 건너뛴다. 키에는 장별 입력과 검토 코드·워크플로가 들어간다. artifact가 만료되면 다시 검토한다.
4. 수동 결과를 확인한 뒤 repository Actions variable `TOY_JAX_WEEKLY=true`로 예약 추론을 활성화한다. 변수 삭제 또는 `false`로 중단한다. `gh run list -w maintenance.yml -e schedule`에서 예약 run의 **review** job과 artifact 또는 중복 건너뜀을 확인한다. 수동 성공과 예약 실행은 따로 기록한다.

원본 템플릿은 정적 Pages 시작 파일과 drift 검사를 제공한다. AI 검토는 이 교재가 소유한다. PL의 Claude/gh-aw triage는 API 키와 safe outputs를 사용하고, VLIW는 Claude 구독 토큰으로 제안을 만든 뒤 게시 단계에 별도 App 인증을 사용한다. 실행한 작업 및 산출물은 [PL triage](https://github.com/Maokami/programming-languages/actions/runs/47381633869)와 [VLIW proposal](https://github.com/Maokami/vliw-compiler-book/actions/runs/47110558270)에서 확인할 수 있다.
