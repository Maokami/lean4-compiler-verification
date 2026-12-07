# 교재 유지보수

## 교재 유지보수 AI

한 번에 한 장의 실습 하나를 검토한다. 선택된 실습의 한영 학생 본문·힌트·풀이 페이지와 공통 Lean 시작 파일·정답·검사에서 근거를 고른다. 복사 경로가 실습 파일과 다르거나, 대응하는 문단의 코드·행렬 모양 표기 또는 검사기가 요구하는 선언 이름이 다르면 두 원문과 교체 후보를 모델에 제시한다. 이 비교에서 차이가 없으면 각 언어의 과제 설명과 Lean 선언을 발췌해 검토한다. 월요일 01:17 UTC에 예약을 활성화하면 6주에 걸쳐 여섯 장을 방문하고, 같은 장을 다시 방문할 때 다음 실습을 고른다. 실습이 가장 많은 장을 다섯 번 방문하는 30주 동안 각 장의 `WORKSHOP`을 포함해 전체 19개 실습을 모두 검토 대상으로 선택한다. GitHub run ID로 조회한 최초 생성 시각이 장과 실습을 결정하므로 재실행도 같은 자료를 검토한다.

runner는 공개 Qwen3-4B GGUF와 llama.cpp b7760을 받아 SHA-256을 확인하고 loopback에서 추론한다. 모델 서비스로 원고를 전송하지 않는다. 새 입력이나 실패 재시도마다 약 2.52 GB 다운로드와 private runner 시간이 든다. 동일 입력의 보관 결과가 있으면 다운로드와 추론을 건너뛴다.

1. 독립 리뷰와 초기 push 승인 후 `main`의 **Verify textbook** 결과를 확인한다. Actions, GitHub-hosted Linux x64 runner, GitHub Releases와 Hugging Face 다운로드가 필요하다. 워크플로 권한은 `contents: read`와 run·artifact 조회용 `actions: read`다.
2. **Chapter maintenance**에서 장을 선택한다. 실습 ID를 비워 두면 해당 장의 첫 실습을 고른다. 예를 들어 `gh workflow run maintenance.yml --ref main -f chapter=05 -f exercise=C05-TRANSFER`는 5장의 후속 명령 실습을 검토한다. 승차권 워크숍은 같은 명령에서 `exercise=C05-WORKSHOP`을 지정한다.
3. run 요약의 `no_findings`는 선택된 자료에서 모델이 제안을 내지 않았다는 뜻이다. `needs_human_review`면 artifact의 `review.json`에서 SHA·실습·두 인용·교체 전후 문구·검증 방법을 확인한다. 검사기는 각 언어의 `cp -n 원본 대상` 줄에서 원본 인자를 선택된 실습 파일과 대조한다. `./exercises/…`와 `exercises/…`는 동등하다. 교정 후에는 명령 이름과 대상 등 원본 인자 바깥의 문구도 원래 줄과 일치해야 한다. 한영 경로가 모두 틀리면 두 위치를 각각 보고하며, 이 경우 교체 근거는 실제 파일 경로다(`basis: starter_path_check`). 확인한 오류를 모델이 누락하면 실행이 실패한다. 각 후보의 `verification`은 저장소 루트에서 수정 후 실행하는 셸 명령이다. 종료 코드 0은 인용한 근거와 수정된 행이 일치한다는 뜻이다. 시작 선언 이름을 고치는 경우 검사 파일의 코드에 새 이름이 독립된 식별자로 나타나는지 다시 검사한다. 줄 주석, 중첩 블록 주석, 문자열 안의 이름은 근거에서 제외한다. `model_note`는 모델의 설명이며 실제 적용·검증 기록으로 쓰지 않는다. 의미상의 타당성은 사람이 두 문맥을 읽고 판단한다. 공백, 중복 줄, 인용에서 확인할 수 없는 교체 문구, 잘린 추론은 실패로 끝나 재시도할 수 있다.
4. 같은 입력을 다시 실행해 기존 artifact 수와 건너뜀을 확인한다. 키는 실제 전달한 자료(파일·줄 포함), 검토 코드, workflow에 의존한다. 서로 다른 키는 대기 슬롯을 공유하지 않는다. 보존 기간은 최대 90일이다.
5. 예약을 켜기 전에 5장의 `C05-PROBE`와 `C05-TRANSFER`를 새 runner에서 수동 실행해 총시간과 결과를 확인한다. repository Actions variable `TOY_JAX_WEEKLY=true`가 예약 검토를 켜며, 삭제하거나 `false`로 설정하면 중단한다. `gh run list -w maintenance.yml -e schedule`에서 실제 예약 job의 artifact 또는 중복 건너뜀을 별도로 확인한다.
