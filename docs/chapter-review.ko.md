# 장 검토 AI

**Continuous chapter review**(`.github/workflows/chapter-review.md`)는 독자 의견을 기다리지 않고 장을 하나씩 검토해, 근거가 있는 문제만 Issue 하나로 남깁니다. 원고를 고치거나 PR을 만들지 않습니다. 이 기능은 이 설정이 기본 브랜치 `main`에 병합된 뒤에만 동작합니다.

같은 일을 API 비용 없이 실습 하나 단위로 하는 **Chapter maintenance**(로컬 Qwen lane, [교재 유지보수](maintenance.md))와 함께 돌아갑니다. 두 lane이 같은 주에 같은 장을 보지 않도록 Claude lane은 Qwen lane보다 세 장 뒤의 장에서 회전을 시작합니다.

## 무엇을 보나요?

한 장의 영어 원고, 한국어판, `pilot/exercises/NN`과 `pilot/checks/NN`, 그 장에서 쓰는 용어집 행을 읽고 다음을 대조합니다. 자세한 기준과 Issue 형식은 [장 검토 지침](../verso/chapter-review.ko.md)에 있고, intake가 그 파일을 직접 읽어 AI에 넘깁니다.

- 영·한 문장의 양화사, 부정, 함의 방향, 가정, 수와 코드
- 본문 주장과 실제 Lean 선언·출력
- 실습 문장과 검사 파일이 실제로 요구하는 것
- 힌트·풀이가 검사를 통과하는 방향인지
- 복사·검사 명령과 파일 경로
- 장 첫머리의 목표를 본문과 실습이 다루는지

AI는 Lean을 실행할 수 없습니다. Issue는 “컴파일된다”고 단정하지 않고, 관리자가 실행할 검사 명령을 적습니다.

## 언제 실행하나요?

| 사건 | 선택하는 장 |
|---|---|
| 예약: 월 02:37, 월 15:07, 화 07:53 UTC | 그 주의 회전 장부터 시작해, 현재 입력이 아직 검토되지 않은 첫 장 |
| `main`에 장 원고·한국어판·`pilot/exercises/**`·`pilot/checks/**` push | 바뀐 장 중 현재 입력이 검토되지 않은 첫 장 |
| **Run workflow**, `chapter=auto`(기본) | 예약과 같은 회전 |
| **Run workflow**, `chapter=01`–`05` | 그 장. 이미 검토한 입력이면 생략하며, `force`를 켜면 다시 검토 |

예약 실행은 지연되거나 누락될 수 있습니다. 같은 주의 세 슬롯이 서로를 보완하고, 회전 실행은 그 주의 장 하나만 후보로 삼고, 화요일 12:00 UTC까지 실제 검토가 없으면 보정기가 `chapter=auto`로 요청합니다(주 2회까지). [예약 실행 확인](review-recovery.ko.md#예약-실행-확인)

## 중복을 어떻게 막나요?

- **입력 키.** intake(`scripts/chapter_review_intake.py`)가 영·한 장, 그 장의 실습·검사 파일, 해당 용어집 행, 검토 지침과 워크플로 프롬프트의 SHA-256으로 입력 키를 만듭니다. 이 키가 Issue의 `[검토 기록](…#chapter-review-<키>)` 링크에 있거나, 그 키를 보관한 실행(artifact `chapter-review-input-<키>`, 90일)이 AI 작업까지 성공했으면 다시 검토하지 않습니다. finding이 없어 Issue를 만들지 않은 검토도 이 artifact로 기록됩니다.
- **finding 지문.** finding 하나는 영어 원고의 절 태그 하나와 범주 하나에 속하고, 지문은 `sha256("NN|태그|범주")`의 앞 32자입니다. intake가 표를 미리 계산해 넘기므로 AI는 지문을 만들지 않고 복사만 합니다. 열린 `chapter review` Issue와 **not planned**로 닫힌 Issue에 있는 `#finding-<지문>` 링크는 다시 보고하지 않습니다. completed로 닫힌 Issue의 지문은 억제하지 않습니다.
- 모든 키는 Markdown 링크 fragment입니다. gh-aw가 HTML 주석을 지우기 때문입니다.

로컬에서 상태를 보려면 `python3 scripts/chapter_review_intake.py --queue`(읽기 전용)를, 한 장의 키만 보려면 `--key 03`을 실행합니다.

## 관리자는 어떻게 처리하나요?

Issue 제목은 `[Chapter review] ChNN · 요약`, 라벨은 `chapter review`입니다. finding마다 다음 중 하나를 고릅니다.

1. 직접 고칩니다. PR 본문에 `Refs #<issue>`를 쓰고, 모두 고치면 Issue를 completed로 닫습니다.
2. AI 수정안을 요청합니다. Issue에 `textbook feedback` 라벨을 붙이면 **Continuous reader feedback**이 수정 PR을 만듭니다. AI는 `pilot/checks/**`와 실습 `.lean` 파일을 고칠 수 없으므로, 판정 기준을 바꿔야 하면 사람이 고칩니다.
3. 받아들이지 않습니다. 이유를 댓글로 남기고 **Close as not planned**로 닫습니다.

AI는 Issue를 닫거나 라벨을 바꾸거나 댓글을 달지 않습니다. 쓰기는 Issue 생성 하나뿐입니다.

## 비용과 한도

- sonnet, 실행당 주 세션 USD 0.50, 24턴, 20분, `max-ai-credits` 50. 위협 검사는 Haiku이며 실행당 10 AIC입니다.
- UTC 하루 자동 실행 1회(`scripts/review_capacity.py`). 사람의 Run workflow는 제외합니다.
- 키가 없거나 `TEXTBOOK_AI_MODE`가 `auto`가 아니면 모델 호출 전에 멈추고 작업 요약에 수동 경로를 남깁니다.
- 이미 검토한 입력이면 pre_activation 단계에서 끝나므로 Actions 몇 분만 씁니다.
