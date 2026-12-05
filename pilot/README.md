# Lean 4로 만드는 Toy JAX

## 프로젝트 A까지 읽는 순서 · Chapters 1–6

| 장 | 한국어 | English |
|---|---|---|
| 1 | [행렬 계산과 명제](render/chapter01-ko.html) | [Matrices and propositions](render/chapter01-en.html) |
| 2 | [텐서 식과 환경](render/chapter02-ko.html) | [Expressions and environments](render/chapter02-en.html) |
| 3 | [식 전체에 대한 귀납](render/chapter03-ko.html) | [Induction on expressions](render/chapter03-en.html) |
| 4 | [이중 전치 제거](render/chapter04-ko.html) | [Removing double transposes](render/chapter04-en.html) |
| 5 | [텐서 스택 VM](render/chapter05-ko.html) | [Tensor stack VM](render/chapter05-en.html) |
| 6 | [프로젝트 A · 식 컴파일러](render/chapter06-ko.html) | [Project A · Expression compiler](render/chapter06-en.html) |

Each HTML file opens locally. From `pilot/`, run `lake build Chapter06` with the pinned Lean 4.36.0 toolchain before trying the Chapter 6 exercises. For a complete local check, run `sh verify.sh` here.

## 1장 · 행렬 계산과 명제

[한국어 휴대형 HTML](render/chapter01-ko.html) · [English portable HTML](render/chapter01-en.html)

직사각형에서는 모양으로, 비대칭 정사각형에서는 원소의 좌표로 전치와 가짜 전치를 구별한다. 아래 명령은 `pilot/`에서 실행한다. pod에서 Lean 명령의 경로가 잡혀 있지 않으면 먼저 `export PATH="$HOME/.elan/bin:$PATH"`를 실행한다. 고정 버전은 Lean 4.36.0이다.

```sh
lake build Chapter01
lake env lean Chapter01/Start.lean
cp -n exercises/01/C01-PROBE.lean MyC01Probe.lean
python3 check_chapter01.py C01-PROBE MyC01Probe.lean
```

[시작 파일](exercises/01)을 새 사본에 복사한 뒤 편집한다. 첫 검사는 채울 항목이나 남은 증명 목표를 알려 준다. 풀이 중에는 [힌트](hints/01)를 한 단계씩 열 수 있다. [검사 선언](checks/01)은 독자의 사본을 검사한다. 모든 과제를 시도한 뒤 [실행 가능한 풀이](answers/01)를 대조한다. 한국어와 영어의 Lean 인용은 같은 선언에서 생성한다. 원고는 [한국어](book/01/ko.html)와 [영어](book/01/en.html)에 있다.

1장만 검증하려면 `python3 check_chapter01_release.py`를 실행한다. Lean 산출물과 답안 폴더가 없는 사본에서 독자의 빌드와 검사 경로를 먼저 실행한다. 이어 예시 답안과 한영 렌더를 만들고 커밋된 HTML과 바이트 단위로 대조한다. 1장 렌더만 새 폴더에 만들려면 `python3 build_book.py --chapter 01 --out 새경로`를 실행한다.

## 2장 · 텐서 식과 환경

[한국어 휴대형 HTML](render/chapter02-ko.html) · [English portable HTML](render/chapter02-en.html)

`pilot/`에서 `lake build Chapter02`를 실행하고 `lake env lean Chapter02/Start.lean`으로 부분식의 결과를 확인한다. `C02-PROBE`에서는 행이나 열 하나만 다른 반례를 설계하고, `C02-TRACE`에서는 환경에서 x만 바꿔 덧셈 오류가 바깥 전치에 어떻게 전파되는지 기록한다.

```sh
cp -n exercises/02/C02-PROBE.lean MyC02Probe.lean
python3 check_exercise.py C02-PROBE MyC02Probe.lean
cp -n exercises/02/C02-TRACE.lean MyC02Trace.lean
python3 check_exercise.py C02-TRACE MyC02Trace.lean
```

[시작 파일](exercises/02), [검사 선언](checks/02), [단계별 힌트](hints/02), [실행 가능한 풀이](answers/02)를 이용할 수 있다. 원고는 [한국어](book/02/ko.html)와 [영어](book/02/en.html)에 있다.

2장만 검증하려면 `python3 check_chapter02_release.py`를 실행한다. 답안 폴더와 Lean 산출물이 없는 사본에서 2장을 빌드하고 시작 상태·오답·미완성·다른 풀이를 검사한 뒤, 두 휴대형 HTML을 다시 생성해 커밋한 파일과 대조한다. 2장 렌더만 생성하려면 `python3 build_book.py --chapter 02 --out 새경로`를 실행한다.

## 3장 · 식 전체에 대한 귀납

[한국어 휴대형 HTML](render/chapter03-ko.html) · [English portable HTML](render/chapter03-en.html)

`pilot/`에서 `lake build Chapter01 Chapter03`를 실행하고 `lake env lean Chapter03/Start.lean`으로 본문 예시의 계산을 검산한다. `C03-PROBE`에서는 y만 바꾸어 재조립과 복제를 구별하는 입력 두 개를 고른다. `C03-WRAP`에서는 변수에 전치 두 개를 삽입해도 평가 결과가 같음을 귀납으로 증명한다.

```sh
cp -n exercises/03/C03-PROBE.lean MyC03Probe.lean
python3 check_exercise.py C03-PROBE MyC03Probe.lean
cp -n exercises/03/C03-WRAP.lean MyC03Wrap.lean
python3 check_exercise.py C03-WRAP MyC03Wrap.lean
```

[시작 파일](exercises/03), [검사 선언](checks/03), [단계별 힌트](hints/03), [실행 가능한 풀이](answers/03)를 이용할 수 있다. 원고는 [한국어](book/03/ko.html)와 [영어](book/03/en.html)에 있다.

3장만 검증하려면 `python3 check_chapter03_release.py`를 실행한다. 답안 디렉터리와 Lean 산출물이 없는 사본에서 실습을 검사한 뒤 두 휴대형 HTML을 다시 생성해 커밋한 파일과 대조한다. 3장 렌더만 생성하려면 `python3 build_book.py --chapter 03 --out 새경로`를 실행한다.

## 4장 · 이중 전치 제거

[한국어 휴대형 HTML](render/chapter04-ko.html) · [English portable HTML](render/chapter04-en.html)

1장의 전치 두 번 정리를 2장의 행렬 식과 오류 평가기에 적용하고, 3장에서 배운 귀납으로 모든 식의 평가 결과를 보존한다. 전치가 한 개일 때는 남겨야 하고, 연속한 두 개는 실제로 사라져야 한다. `C04-LITERAL`에서는 리터럴의 전치를 미리 계산하되 기존 이중 전치 규칙도 유지한다.

```sh
lake build Chapter04
lake env lean Chapter04/Start.lean
cp -n exercises/04/C04-LITERAL.lean MyC04Literal.lean
python3 check_exercise.py C04-LITERAL MyC04Literal.lean
```

[시작 파일](exercises/04), [검사 선언](checks/04), [단계별 힌트](hints/04), [실행 가능한 풀이](answers/04)를 이용할 수 있다. 원고는 [한국어](book/04/ko.html)와 [영어](book/04/en.html)에 있다.

4장만 검증하려면 `pilot/`에서 `python3 check_chapter04_release.py`를 실행한다. 답안 디렉터리와 Lean 산출물이 없는 사본에서 먼저 실습을 검사하고, 배포 답안과 한영 렌더를 다시 확인한다. 4장 렌더만 생성하려면 `python3 build_book.py --chapter 04 --out 새경로`를 실행한다.

## 5장 · 텐서 스택 VM

[한국어 휴대형 HTML](render/chapter05-ko.html) · [English portable HTML](render/chapter05-en.html)

스택 높이 2에서 성공과 모양 오류가 갈리는 조건을 찾아내고, 두 명령열을 이어 실행할 때 앞부분의 결과가 후속 명령에 어떻게 전달되는지 확인한다. `C05-PROBE`에서는 부족한 피연산자와 맞지 않는 모양을 구별한다. `C05-TRANSFER`에서는 후속 명령이 사용할 스택을 만드는 두 명령열을 직접 작성한다.

```sh
lake build Chapter05
lake env lean Chapter05/Start.lean
cp -n exercises/05/C05-PROBE.lean MyC05Probe.lean
python3 check_exercise.py C05-PROBE MyC05Probe.lean
cp -n exercises/05/C05-TRANSFER.lean MyC05Transfer.lean
python3 check_exercise.py C05-TRANSFER MyC05Transfer.lean
```

원고는 [한국어](book/05/ko.html)와 [영어](book/05/en.html)에 있다. [시작 파일](exercises/05), [검사 선언](checks/05), [단계별 힌트](hints/05), [실행 가능한 풀이](answers/05)를 두 언어에서 공통으로 사용한다.

5장만 검증하려면 `pilot/`에서 `python3 check_chapter05_release.py`를 실행한다. 답안과 Lean 산출물이 없는 사본에서 두 실습의 시작 상태, 대안 풀이, 오답과 미완성을 검사하고 배포 답안과 한영 렌더를 다시 확인한다. 5장 렌더만 생성하려면 `python3 build_book.py --chapter 05 --out 새경로`를 실행한다.

## 6장 · 프로젝트 A · 식 컴파일러

4장의 최적화와 5장의 VM 사이에 명령 생성기를 놓는다. 왼쪽과 오른쪽이 서로 다른 모양 오류를 내는 식으로 평가 순서를 확인하고, 임의의 시작 스택과 후속 코드에 대해 최적화부터 실행까지의 정리를 증명한다.

```sh
lake build Chapter06
lake env lean Chapter06/Start.lean
cp -n exercises/06/C06-PREDICT.lean MyPredict.lean
python3 check_exercise.py C06-PREDICT MyPredict.lean
cp -n exercises/06/C06-RESUME.lean MyResume.lean
python3 check_exercise.py C06-RESUME MyResume.lean
```

[한국어 원고](book/06/ko.html)와 [English manuscript](book/06/en.html)는 같은 [Lean 코드](Chapter06)와 [답안](answers/06)을 인용한다. [실습](exercises/06), [힌트](hints/06), [검사](checks/06)는 문제 ID로 찾는다. 6장만 검산하려면 `python3 check_chapter06_release.py`, 한영 HTML만 새 경로에 만들려면 `python3 build_book.py --chapter 06 --out 새경로`를 실행한다.
