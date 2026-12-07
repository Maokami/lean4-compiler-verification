# Lean 4와 컴파일러 검증 · Lean 4 and Compiler Verification

[한국어 목차](https://maokami.github.io/lean4-compiler-verification-public/index-ko.html) · [English contents](https://maokami.github.io/lean4-compiler-verification-public/index-en.html)  
[1장 시작하기](https://maokami.github.io/lean4-compiler-verification-public/chapter01-ko.html) · [Start Chapter 1](https://maokami.github.io/lean4-compiler-verification-public/chapter01-en.html)

작은 텐서 언어 Toy JAX에서 두 행렬을 더할 때, 최적화와 컴파일을 거친 프로그램도 같은 값이나 같은 오류를 낼까? 여섯 장에 걸쳐 Lean 4로 식의 의미를 정의하고, 최적화 함수를 작성한 뒤, 생성한 명령을 실행해 원래 식과 결과가 같음을 증명한다.

Build a small tensor language, write an optimizer and a compiler, and prove that the compiled program preserves both values and errors. Start by running a Lean expression in Chapter 1. Each chapter pairs the compiler example with an independent workshop.

## 실습 · Practice

1. [실습 ZIP](https://maokami.github.io/lean4-compiler-verification-public/practice.zip)을 빈 폴더에 푼다. Extract the practice ZIP, or use a repository checkout. Both contain the same Lean project under `pilot/`.
2. [Lean 설치](https://lean-lang.org/install/) 후 터미널에서 아래 명령을 실행한다. With elan installed, run the following to evaluate your first expression with the project's pinned Lean version.

   ```sh
   cd pilot
   lean Chapter01/First.lean
   ```

3. 첫 출력은 `5`다. [장별 실습 안내](pilot/README.md)에서 시작 파일을 고르고 Python 3으로 제출을 검사한다. Public readers can follow the [Korean](https://maokami.github.io/lean4-compiler-verification-public/practice-ko.html) or [English practice guide](https://maokami.github.io/lean4-compiler-verification-public/practice-en.html) with the commands in each chapter.

## 교재 제작 · Contributing

[한영 원고](book/chapters) · [빌드·검증과 교정 안내 / Contributor guide](docs/contributing.md) · [유지보수 자동화 / Maintenance](docs/maintenance.md)
