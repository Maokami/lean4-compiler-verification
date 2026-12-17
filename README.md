# Lean 4와 컴파일러 검증

작은 행렬 언어의 컴파일러를 만들고, 최적화하고 스택 명령으로 옮긴 프로그램이 원래 식과 같은 값, 같은 첫 오류를 낸다는 것을 Lean 4로 증명하는 교재다. 서문과 Lean 4를 익히는 0장 뒤에 두 부 다섯 장이 이어지며, 각 장은 연습과 과제로 끝난다.

[한국어판 읽기](https://maokami.github.io/lean4-compiler-verification/ko/) · [1장부터 읽기](https://maokami.github.io/lean4-compiler-verification/ko/chapter-01/index.html) · [실습 파일](https://maokami.github.io/lean4-compiler-verification/ko/practice/index.html) · [English](#english)

## 시작하기

1. [실습 ZIP](https://maokami.github.io/lean4-compiler-verification/practice.zip)을 빈 폴더에 푼다(저장소 checkout도 된다).
2. [Lean을 설치](https://lean-lang.org/install/)하고 아래 명령으로 1장 파일을 실행한다.
3. 출력을 1장 본문의 기대 출력과 비교한다. 연습 문제의 검사기는 Python 3으로 돈다.

```sh
cd pilot
lake build Chapter01
lake env lean Chapter01/Core.lean
```

## 차례

| 부 | 장 | 제목 |
|---|---|---|
| 제1부 식의 의미 | 1 | 행렬과 식의 값 |
| | 2 | 오류가 있는 평가와 왼쪽 우선 |
| | 3 | 최적화와 의미 동치 |
| 제2부 기계로 옮기기 | 4 | 스택 기계와 명령열 |
| | 5 | 코드 생성의 정확성 |

Lean을 처음 써도 1장부터 따라올 수 있다. 명세와 증명을 먼저 연습하고 싶다면 자매 교재 [만들며 배우는 의존 타입](https://maokami.github.io/lean4-dependent-types/)을 함께 볼 수 있다(선택).

## 질문과 정정

[질문하기](https://github.com/Maokami/lean4-compiler-verification/discussions/categories/q-a) · [정정 제안](https://github.com/Maokami/lean4-compiler-verification/issues/new?template=correction.md). 장 페이지 끝 「질문과 의견」에서 문단을 골라 보낼 수도 있다. 교재를 직접 고치려면 [빌드·검증과 교정 안내](docs/contributing.md)를 본다.

## 라이선스

본문은 [CC BY 4.0](LICENSE-CC-BY-4.0.txt), 코드는 [Apache-2.0](LICENSE)이다. 자세한 범위는 [기여 조건과 라이선스](docs/contributing.md#기여-조건과-라이선스)에 있다.

---

## English

Build a compiler for a small matrix language, and prove in Lean 4 that the optimized program, translated into stack instructions, returns the same value and the same first error as the source expression. After the preface and a Chapter 0 that introduces Lean 4, the book has two parts and five chapters, each ending with exercises and homework.

[Read the book](https://maokami.github.io/lean4-compiler-verification/) · [Start with Chapter 1](https://maokami.github.io/lean4-compiler-verification/chapter-01/index.html) · [Practice files](https://maokami.github.io/lean4-compiler-verification/practice/index.html)

### Getting started

1. Extract the [practice ZIP](https://maokami.github.io/lean4-compiler-verification/practice.zip) into an empty folder (a repository checkout works too).
2. [Install Lean](https://lean-lang.org/install/) and run the Chapter 1 file with the commands above.
3. Compare the output with the expected outputs in Chapter 1. The exercise checker runs on Python 3.

### Contents

Part 1, The Meaning of Expressions: 1 Matrices, Expressions, and Their Values · 2 Evaluation with Errors and Left-to-Right Order · 3 Optimization and Semantic Equivalence. Part 2, Translating to a Machine: 4 A Stack Machine and Instruction Sequences · 5 Correctness of Code Generation.

No prior Lean experience is assumed. The sister book [Dependent Types by Construction](https://maokami.github.io/lean4-dependent-types/) is optional preparation in specifications and proofs.

### Questions and corrections

[Ask a question](https://github.com/Maokami/lean4-compiler-verification/discussions/categories/q-a) · [Suggest a correction](https://github.com/Maokami/lean4-compiler-verification/issues/new?template=correction.md), or use the "Questions and feedback" panel at the end of each chapter. To change the book yourself, see the [contributor guide](docs/contributing.md).

### License

Text under [CC BY 4.0](LICENSE-CC-BY-4.0.txt), code under [Apache-2.0](LICENSE); contributions are accepted under the same terms.
