# 장 검토 지침

이 문서는 `Continuous chapter review`(`.github/workflows/chapter-review.md`)가 한 장을 검토할 때 따르는 기준이다. intake(`scripts/chapter_review_intake.py`)가 이 파일을 직접 읽어 프롬프트에 넣고, 파일 내용을 입력 지문에 포함한다. 이 문서를 고치면 모든 장이 다시 검토 대상이 된다.

## 대상

한 번에 한 장을 본다.

- 영어 정본 `verso/ToyJaxBook/ChNN.lean`
- 한국어판 `verso/ToyJaxBook/Translations/ChNN.lean` (첫 두 줄은 원문·용어 지문 헤더다. 헤더 자체는 검토하지 않는다)
- 실습 시작 파일 `pilot/exercises/NN/*.lean`과 검사 파일 `pilot/checks/NN/*.lean`
- 그 장에서 쓰는 용어집 행

영어가 정본이다. 한국어가 영어와 다르면 한국어를 고치는 제안을 기본으로 한다. 영어 자체가 Lean 선언이나 검사와 어긋나면 영어를 고치고 한국어 대응 문장도 함께 고치는 제안을 쓴다.

## 검토 축과 범주

finding 하나는 영어 원고의 절 태그(anchor) 하나와 아래 범주 하나에 속한다. 범주 이름은 지문 표의 키와 같다.

| 범주 | 무엇을 보나 |
|---|---|
| `translation` | 영·한 문장의 양화사(모든/어떤), 부정, 함의 방향, 가정, 수, 행렬 모양, 인라인 코드가 같은가. ```` ```lean ```` 블록과 `leanOutput`은 두 판에서 바이트 단위로 같아야 한다 |
| `lean-claim` | 본문이 말하는 선언 이름, 타입, `#eval` 결과, 오류 메시지가 실제 Lean 블록과 맞는가 |
| `exercise-check` | 실습 문장이 요구하는 것과 `pilot/checks/NN/ID.lean`이 실제로 검사하는 것(선언 이름, 명제, `#print axioms`)이 같은가 |
| `hint-solution` | 힌트가 검사를 통과하는 방향을 가리키는가. 풀이 블록(```` ```lean -keep ````)이 시작 파일의 선언 이름·타입과 맞고 검사가 요구하는 것을 증명하는가 |
| `commands` | `cp -n` 원본 경로, 검사 명령(`python3 check_exercise.py ID 파일` 또는 장별 `check_chapterNN.py`), 사본 파일 이름, Lean 버전 표기가 실제 파일과 맞는가 |
| `goals` | 장 첫머리의 *목표* 항목을 장 본문과 실습이 실제로 다루는가 (anchor는 장 태그 `chNN`) |

## finding이 아닌 것

- 뜻을 보존한 번역 선택, 어순, 문체, 존댓말 여부
- 의도적으로 끝나지 않은 시작 파일(`done`, 빈 예측값)
- PowerShell 안내처럼 한국어로 옮긴 자리표시자(`Copy-Item 원본 사본`)
- 확인할 수 없는 추측. Lean을 실행할 수 없으므로 “컴파일된다/안 된다”고 단정하지 않는다
- 이미 보고된 finding(지문 표에서 빠진 anchor·범주, 억제 목록에 있는 문제)

## 확신도

- **높음**: 두 원문을 그대로 인용해 차이를 보일 수 있고, 고칠 문구가 하나로 정해진다.
- **중간**: 차이는 분명하지만 어느 쪽을 고칠지 사람이 정해야 한다.
- **낮음**: 독자가 오해할 가능성이 있다는 정도다. 낮음은 다른 finding이 없을 때만 1개까지 쓴다.

## Issue 형식

finding이 있을 때만 Issue 하나를 만든다. 한국어로 쓰고 아래 형식을 그대로 따른다. `RUN_URL`은 프롬프트의 검토 기록 링크에서 `#` 앞부분이다.

```
검토 대상: NN장 · 커밋 `<sha 앞 12자>` · <스냅샷 시각 KST>

### F1 · <한 줄 요약> (확신도: 높음|중간|낮음)
- 범주: `translation` · 위치: `verso/ToyJaxBook/ChNN.lean` L<줄> (#<anchor>) · `verso/ToyJaxBook/Translations/ChNN.lean` L<줄> · `pilot/checks/NN/<ID>.lean` L<줄>
- 근거 인용: "<영어 원문>" / "<한국어 원문 또는 Lean 코드>"
- 문제: <무엇이 왜 틀렸나>
- 제안: `<before>` → `<after>`
- 검증 방법: `python3 check_exercise.py <ID> <사본>` (pilot/에서) 또는 `lake build ToyJaxBook.ChNN` (verso/에서) 또는 두 줄을 나란히 비교
- 지문: [F1](RUN_URL#finding-<지문 표의 값>)

### F2 · …

[검토 기록](RUN_URL#chapter-review-<입력 키>)
```

- 위치의 줄 번호는 검토한 커밋 기준이다. 해당 없는 위치는 뺀다.
- 지문은 지문 표에서 그 anchor와 범주의 값을 그대로 복사한다. 표에 없는 조합은 이미 보고된 것이므로 쓰지 않는다.
- 같은 anchor·범주의 문제가 여러 개면 finding 하나로 묶는다.
- HTML 주석을 쓰지 않는다. gh-aw가 지운다.

## 사람의 처리

1. Issue의 finding을 읽고 셋 중 하나를 고른다.
   - 직접 고친다: PR 본문에 `Refs #<issue>`를 쓰고, 다 고치면 Issue를 completed로 닫는다.
   - AI 수정안을 요청한다: Issue에 `textbook feedback` 라벨을 붙이면 독자 의견 워크플로가 수정 PR을 만든다.
   - 받아들이지 않는다: 이유를 댓글로 남기고 **Close as not planned**로 닫는다. 그 finding의 지문은 이후 검토에서 다시 보고되지 않는다.
2. completed로 닫힌 Issue의 지문은 억제하지 않는다. 같은 문제가 다시 생기면 다시 보고된다.
3. 열린 Issue의 finding도 중복 보고를 막기 위해 억제된다. not planned 결정을 되돌리려면 Issue를 Reopen한 뒤 **Close as completed**로 닫는다. 같은 입력은 다시 검토하지 않으므로, 원고가 바뀌지 않았다면 수동 실행에서 장을 지정하고 `force`를 켠다.
