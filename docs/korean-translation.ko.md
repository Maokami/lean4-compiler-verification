# 한국어판을 갱신하는 방법

영어 원고 `verso/ToyJaxBook/ChNN.lean`이 정본이다. 한국어 원고는 `verso/ToyJaxBook/Translations/ChNN.lean`이고, 첫 두 줄에 원문·용어 지문을 둔다.

```
-- English SHA-256: <영어 장의 지문>
-- Terminology SHA-256: <그 장에서 쓰는 용어집 항목의 지문>
```

두 지문이 현재 영어 원고와 용어집에 맞는 장만 한국어판에 게시된다. 맞지 않으면 그 장의 한국어 페이지는 **번역 갱신 대기**를 표시하고 같은 위치의 영어 원문으로 안내한다. 상태는 `verso/translation.py`가 계산한다. **일치**(`current`), **원문 또는 용어 변경**(`stale`, 헤더가 없는 경우 포함), **번역 없음**(`missing`)의 세 가지다.

## 한 장이 게시되기까지

1. **Continuous Korean translation**(`.github/workflows/korean-translation.md`)은 영어 장·번역·용어집·용어 근거 파일이 `main`에 push될 때, 매일 03:19와 15:49 UTC의 예약 실행, 수동 실행 때 대기열을 확인한다. 예약 실행은 지연되거나 누락될 수 있다. 두 번째 슬롯과 push 트리거가 그날 몫을 회수한다.
2. 대기열은 지문이 낡은 장을 먼저, 그다음 번역이 없는 장을 장 번호순으로 고른다. 한 실행은 한 장만 맡는다.
3. 한국어 장을 바꾸는 PR이 하나라도 열려 있으면 대기열 전체가 기다린다. 한 번에 번역 제안 하나만 검토하기 위해서다. 상태판(#8)과 실행 요약에 보류 사유가 나온다.
   - `stale-draft` · 원문 변경 · 번역 갱신 대기: 봇이 연 초안의 지문이 그 사이 바뀐 영어 원고와 맞지 않는다. **이 교재는 낡은 봇 초안을 자동으로 닫거나 교체하지 않는다.** 관리자가 초안을 고쳐 쓰게 하려면 `/revise`([PR 보완 요청](pr-revisions.ko.md))를 쓰고, 새로 받으려면 초안을 닫는다. 닫는 즉시 그 지문은 소유자 결정으로 기록되므로(아래 4항), 영어가 이미 바뀐 장은 새 지문으로 다음 실행에서 다시 선택된다.
   - `under-review` · 번역 검토 중: 지문이 현재 원고와 맞는 봇 초안이다.
   - `human-author`, `multiple-chapters`, `unknown`: 사람이 연 번역 PR, 여러 장을 바꾸는 PR, 용어 파일이나 영어 원고를 함께 바꿔 병합 시점에야 지문을 알 수 있는 PR이다. 사람이 검토해 병합하거나 닫는다.
4. 저장소 소유자가 병합하지 않고 닫은 봇 번역 PR은 결정으로 남는다. 대기열은 닫힌 PR head의 한국어 원고 첫 두 줄을 API로 읽어 거부된 원문·용어 지문을 복원하고, 같은 조합을 다시 제안하지 않는다. PR 본문 표식은 쓰지 않는다. gh-aw가 HTML 주석을 지우기 때문이다. 영어 원고나 관련 용어가 바뀌면 새 조합이 되어 다시 선택된다. PR 코드는 checkout하거나 실행하지 않는다.
   - 같은 조합으로 번역을 다시 받으려면 닫힌 PR에 `translation: retry` 라벨을 붙인다.
   - 기존 제안을 다시 검토하려면 그 PR에서 **Reopen pull request**를 누른다.
   - 봇이나 다른 사용자가 닫은 PR, 병합된 PR, 사람이 연 PR은 결정으로 보지 않는다.
   - PR이 용어집이나 용어 근거 파일을 함께 바꾸면 헤더의 용어 지문은 제안된 용어 기준이다. 이때는 PR 기준 커밋(`base.sha`)의 용어 파일로 그 장의 용어 지문을 다시 계산해 비교한다. 기준 파일을 읽지 못하면 결정 없이 진행한다.
   - 이력 조회는 최대 10페이지(1,000건), API 요청 120회, 30초까지다. 한도에 닿으면 실행 요약에 남기고 확인한 결정만 적용한다.
5. 에이전트는 번역 한 장과 그 장에 필요한 용어집 행·용어 근거를 같은 draft PR(`[Korean translation] `)로 제안한다. 허용 파일은 `verso/ToyJaxBook/Translations/Ch*.lean`, `verso/ToyJaxBook/Glossary.lean`, `verso/term-evidence.json`뿐이다. 영어 원고, `pilot/`, 테스트, 워크플로는 바꿀 수 없다.
6. 검토자는 두 원고를 나란히 읽는다. 정의·정리·실습 문장에서 양화사(모든/어떤/많아야 하나), 부정, 함의의 방향, 가정이 같은지 본다. 예를 들어 영어가 “every matrix”라고 하면 한국어도 “임의의 행렬”이어야 하고, 실습 문장은 `pilot/checks/NN/ID.lean`이 실제로 요구하는 것과 같아야 한다. 같은 커밋의 **Textbook verification**이 통과했는지 확인한다.
7. 읽을 준비가 되면 **Ready for review**로 바꾸고, 관리자가 현재 커밋을 승인한 뒤 **Merge**한다. 이 교재는 번역 자동 병합을 아직 켜지 않았다(P2). 병합 뒤 Pages가 다시 게시되면 그 장의 한국어 페이지가 열린다.

봇이 만든 PR에는 일반 PR CI가 시작되지 않을 수 있다(GitHub App이 없을 때). 이 경우 후속 워크플로가 PR head를 빌드해 같은 이름의 **Textbook verification** 상태를 기록한다.

## 번역 규칙

`python3 verso/translation.py --check NN`이 다음을 검사한다.

- 문단·목록·제목·힌트를 같은 순서로 모두 옮긴다.
- 코드 블록은 바이트 단위로 같다. ```` ```lean ```` 블록과 옵션, `leanOutput`, `cp -n`·`python3 check_*.py`·`lake` 명령 블록, 인라인 코드, 링크 목적지, 절 태그(`tag := …`), 실습 ID(`CNN-NAME`), 버전 번호를 바꾸지 않는다. PowerShell 안내의 `Copy-Item 원본 사본`만 예외로 자리표시자를 옮긴다.
- 허용되는 import 차이는 `import ToyJaxBook.ChMM` → `import ToyJaxBook.Translations.ChMM`뿐이다. 두 판이 같은 이름의 Lean 선언을 각자 elaborate하기 때문이다.
- 용어집의 표기를 쓰고 금지 변형을 쓰지 않는다.

## 용어를 정할 때

[영한 용어집](../verso/ToyJaxBook/Glossary.lean)의 표가 표제어의 단일 원본이다. [근거와 금지 변형](../verso/term-evidence.json)에 피할 표기(예: `형상` 대신 `모양`, `택틱` 대신 `전술`)와, 있으면 자료의 종류·링크·절을 기록한다. 새 표제어는 TTA 정보통신용어사전(terms.tta.or.kr)에서 같은 개념을 먼저 찾는다. 외부 근거가 없는 표제어는 이 교재의 편집 선택으로 PR 본문에 표시한다. 표제어를 바꾸면 그 용어를 쓰는 모든 장의 용어 지문이 바뀌어 대기열에 다시 들어간다.

## 자동화가 멈췄을 때

`TEXTBOOK_AI_MODE=manual`, API 키 부재, 같은 커밋의 최근 24시간 실패, UTC 하루 자동 실행 상한(1회) 중 하나면 유료 에이전트를 시작하지 않고 실행 요약에 수동 경로를 남긴다. 사람이 **Run workflow**로 실행하면 상한과 실패 보류를 건너뛴다. 저장소 루트에서 같은 일을 직접 할 수 있다.

```sh
python3 scripts/translation_intake.py --queue   # 대기열, 열린 제안의 보류 사유, 다음 선택 (GitHub 읽기만)
python3 verso/translation.py --queue            # 지문이 낡은 장, 번역 없는 장
python3 verso/translation.py --chapter 2        # 2장의 지문 헤더와 그 장의 용어집 항목
python3 verso/translation.py --check 2          # 작성한 2장의 대응 검사
python3 verso/translation.py --preface          # 서문의 지문 헤더 (낡으면 장처럼 대기 페이지)
```

먼저 내용을 대조한 뒤 `--chapter`가 출력한 두 줄로 헤더를 바꾼다. 실행당 예산은 USD 0.70, 45턴, 30분, `max-ai-credits` 70이다. [서비스별 용량 복구](review-recovery.ko.md)

닫힌 번역 PR의 결정 이력을 끝까지 읽지 못하면(API 오류, 요청·시간·쪽 상한) 그 실행은 어느 장도 제안하지 않고 작업 요약에 `Translation proposals are held`를 남깁니다. 소유자가 이미 닫은 같은 지문의 번역을 다시 제안하는 비용을 막기 위해서입니다. 다음 실행이나 수동 실행이 이력을 다시 읽습니다.
