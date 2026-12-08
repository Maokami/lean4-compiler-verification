# 개편판 다섯 장: 목표, 원전, 시작 경로

이 문서는 `redesign/`에 있는 개편판 다섯 장의 안내다. 개편판은 한국어로 먼저 쓴 원고이며, 공개 사이트와 실습 ZIP에는 들어가지 않는다. 공개 사이트의 현행판은 영어 정본 `verso/ToyJaxBook/Ch01–06.lean`의 여섯 장과 그 한국어판(`verso/ToyJaxBook/Translations/`)이고, 이 문서가 다루지 않는다. 개편의 근거와 장별 설계는 [`curriculum-redesign.ko.md`](curriculum-redesign.ko.md)에, 장 사이 선언의 약속과 통합 기록은 [`redesign/INTEGRATION.md`](../redesign/INTEGRATION.md)에 있다.

**책의 질문.** 행렬을 계산하는 식을 고쳐 쓰고 스택 명령으로 옮겨도, 성공하면 같은 행렬을 다음 명령에 넘기고 실패하면 같은 첫 오류를 보고한다는 것을 어떻게 증명할까?

책 전체가 한 식 $E=T(T(x+⟨B⟩))$를 따라간다. $x$에 $2×3$ 행렬 $A$를 넣으면 합 $S$를 두 번 전치해 $S$가 나오고, 열벡터 $D$를 넣으면 덧셈이 모양 오류 $(3×1, 2×3)$로 멈춘다. 장마다 이 두 입력을 다시 계산한다.

## 두 부

| 부 | 큰 질문 | 장 |
|---|---|---|
| 제1부 식의 의미 | 행렬 식은 무엇을 계산하며, 두 식이 같은 결과를 낸다는 것은 무엇이고 어떻게 증명하는가? | 1–3장 |
| 제2부 기계로 옮기기 | 나무를 한 줄의 명령으로 옮겨 실행해도 소스가 약속한 값과 첫 오류가 그대로 나온다는 것을 어떻게 증명하는가? | 4–5장 |

## 장별 목표와 원전

목표는 장을 마친 독자가 할 수 있는 일이다. 원전은 각 원고가 본문에서 실제로 밝힌 것만 적었다. 기준 책은 *The Hitchhiker's Guide to Logical Verification* 2026판이고, PL 교재는 `Maokami/programming-languages`다.

| 장 | 이끄는 질문 | 목표 | 번호 붙은 결과 | 원전 |
|---|---|---|---|---|
| 1 행렬 식과 값 | 입력을 아직 모를 때 전치 두 번을 지워도 될까? | 식과 그 식이 내는 값을 구별하고, 좌표를 따라가 모든 입력에서 전치 두 번이 원래 행렬을 돌려준다는 것을 증명한다. Lean의 구조체, 데이터 타입, 패턴 매칭 재귀로 이를 적는다. | 정의 1.1(행렬), 정의 1.2(값), 정리 1.3(두 번 전치) | PL 교재 1장(정수 식을 나무로 두고 값을 재귀로 읽는 구조) |
| 2 첫 오류의 평가 | 덧셈이 끝나지 못하면 어느 오류가 식의 결과인가? | 값과 오류를 모두 결론으로 갖는 평가 규칙 여덟 개를 읽고 유도를 그린다. 규칙과 계산 함수가 같은 결과를 낸다는 것을 두 방향으로 증명하고, 1장의 식이 같은 값을 낸다는 것을 보인다. | 정의 2.1(평가 규칙), 정리 2.2(규칙과 계산의 대응), 정리 2.3(1장 식의 값) | PL 교재 1장의 평가 판단과 대응 정리, 기준 책 9.3절의 큰걸음 의미론 |
| 3 최적화와 의미 동치 | 서로 붙은 두 전치는 큰 식 안에서도 지워도 될까? | 값과 첫 오류까지 같다는 의미 동치를 정의한다. 두 전치를 지우는 규칙이 어떤 문맥에서도 옳다는 것을 규칙 귀납으로, 순회 최적화기가 결과를 보존하고 연속 전치를 남기지 않는다는 것을 각각 증명한다. | 정의 3.1·3.2·3.5·3.7, 보조정리 3.3, 정리 3.4·3.6·3.8 | 기준 책 9장(규칙을 귀납 술어로 옮겨 규칙 귀납으로 증명), 10.1절(극단에서 정의를 시험하는 사례), 11.8절(프로그램 동치와 합동 규칙). 합류성은 Baader·Nipkow, *Term Rewriting and All That* |
| 4 스택 기계와 명령열 | 나무를 한 줄의 명령으로 읽을 때 중간값은 어디에 남는가? | 명령 하나의 전이와 명령열의 실행을 정의하고 손으로 실행한다. 두 명령열을 이어 실행한 결과가 앞부분의 결과로 뒷부분을 실행한 것과 같다는 것을, 시작 스택을 일반화한 귀납으로 증명한다. | 정의 4.1(한 명령), 정의 4.2(명령열), 정리 4.3(순차 실행) | Leroy, *The Formal Verification of Compilers* 강의 슬라이드 19–23(스택 기계), 기준 책 6.7절(귀납가정을 일반화하는 함정) |
| 5 코드 생성의 정확성 | 생성한 코드 뒤에 무엇을 붙여도 소스의 약속을 지킬까? | 식에서 명령을 내는 번역을 정의하고, 생성 코드가 어떤 시작 스택에서도 소스의 값이나 첫 오류를 낸다는 것을 증명한다. 그 결과를 최적화(정리 3.6)와 순차 실행(정리 4.3)에 이어 호출자의 뒷코드까지 포함한 정리를 새 귀납 없이 얻는다. 왼쪽부터 번역해야 하는 이유를 반례로 설명한다. | 정의 5.1(코드 생성), 정리 5.2(생성 코드와 시작 스택), 정리 5.3(최적화한 코드와 후속 실행) | Leroy의 컴파일러 검증 강의(산술식을 스택 기계로 옮기는 번역), Leroy, “Formal verification of a realistic compiler”, *Communications of the ACM* 52(7), 2009(CompCert). 기준 책 6장·9.4절·10장은 증명 방식과 경계 사례의 본보기 |

각 장은 절 7–9개로 이루어진다. 마지막 절은 「이 장에서 새로 소개한 Lean 구성 요소」다. 연습은 본문 밖의 Exercise·Homework 시트에 있다. Homework의 한 줄기는 정수 배율 스칼라곱 $a·e$를 1장부터 5장까지 소스, 최적화, 기계, 번역에 차례로 더한다.

## 시작 경로

저장소 루트에서 elan과 Python 3으로 실행한다. Lean은 `redesign/lean-toolchain`이 고정한 4.36.0이다. `redesign/`은 `pilot/`을 경로 의존성으로 읽으므로 처음 빌드할 때 `pilot/`도 함께 빌드된다.

```sh
cd redesign && lake build && cd ..                       # 다섯 장의 Lean 모듈
python3 tools/redesign.py render --out /tmp/toyjax-redesign
# /tmp/toyjax-redesign/index.html이 목차다. 장은 chNN/ko.html, 시트는 chNN/sheets/, 풀이는 chNN/answers/
```

| 장 | 원고 | Lean 모듈 | 시트(시작 파일) | 시트 실행 |
|---|---|---|---|---|
| 1 | `redesign/ch01/ko.html` | `redesign/Redesign01/` | `redesign/ch01/sheets/Exercise.lean`, `Homework.lean` | `cd redesign && lake env lean ch01/sheets/Exercise.lean` |
| 2 | `redesign/ch02/ko.html` | `redesign/Redesign02/` | `redesign/ch02/sheets/Exercise.lean`, `Homework.lean` | `cd redesign && lake env lean ch02/sheets/Exercise.lean` |
| 3 | `redesign/ch03/ko.html` | `redesign/Redesign03/` | `redesign/ch03/sheets/Exercise.lean`, `Homework.lean` | `cd redesign && lake env lean ch03/sheets/Exercise.lean` |
| 4 | `redesign/ch04/ko.html` | `redesign/Redesign04/` | `redesign/ch04/sheets/Exercise.lean`, `Homework.lean` | `cd redesign && lake env lean ch04/sheets/Exercise.lean` |
| 5 | `redesign/ch05/ko.html` | `redesign/Redesign05/` | `redesign/ch05/sheets/Exercise.lean`, `Homework.lean` | `cd redesign && lake env lean ch05/sheets/Exercise.lean` |

시트를 실행하면 채우지 않은 `sorry`마다 경고가 나온다. 모두 채운 뒤 경고가 없으면 끝난 것이다. 풀이는 같은 장의 `answers/`에 있다. 원고 파일은 렌더 전의 원본이어서 `{{이름}}`(Lean 조각), `$…$`(수식), `[[rule …]]`(추론 규칙)이 그대로 보인다. 읽을 때는 렌더한 페이지를 연다.

원고나 Lean을 고친 뒤에는 `python3 tools/redesign.py verify`로 검사한다. 이 검사는 `sh tools/verify.sh`의 한 단계이기도 하다. 글꼴을 내장한 HTML과 PDF가 필요하면 [`redesign/README.md`](../redesign/README.md)의 `pack`을 쓴다.
