# Lean 4와 컴파일러 검증 · Lean 4 and Compiler Verification

0장에서 이 책에 필요한 Lean 4를 익힌 뒤, 세 부 열 장(총 11개 장, 67개 실습)에 걸쳐 작은 행렬 언어 Toy JAX와 컴파일러를 만든다. 제1부에서는 식의 값·첫 오류·의미 동치·최적화기를, 제2부에서는 스택 기계와 코드 생성을, 제3부에서는 모양 검사와 작은걸음 기계 의미론, 앞·뒤 시뮬레이션과 종단간 정리의 사슬을 증명한다.

Start with Chapter 0 to learn the Lean 4 you need, then build the small matrix language Toy JAX and verify its compiler across ten chapters in three parts (eleven chapters and 67 exercises in total): evaluation and optimization in Part 1, a stack machine and code generation in Part 2, and shape checking, small-step semantics, and forward and backward simulation in Part 3.

## 첫 실행 · First session

저장소 루트에서 시작한다. Install elan and Python 3 first. With elan on your PATH, run the following commands from the repository root.

```sh
cd pilot
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install leanprover/lean4:v4.36.0
lean --version
lake build Chapter01
lake env lean Chapter01/Core.lean
```

The output is what Chapter 1 prints for its first examples: matrices and their transposes. 출력이 1장 본문의 기대 출력과 같으면 설치가 끝난 것이다. 아래 1장으로 들어간다. [Lean 설치 / Install Lean](https://lean-lang.org/install/)

## 목차와 학생용 입력 · Chapters and student files

| 장 | 한국어 | English | 첫 실습 / First exercise |
|---|---|---|---|
| 0 | [Lean 4 도구 상자: 정의하고 증명하기](https://maokami.github.io/lean4-compiler-verification/ko/chapter-00/index.html) | [A Lean 4 Toolkit: Defining and Proving](https://maokami.github.io/lean4-compiler-verification/chapter-00/index.html) | [C00-EVAL](exercises/00/C00-EVAL.lean) |
| 1 | [행렬과 식의 값](https://maokami.github.io/lean4-compiler-verification/ko/chapter-01/index.html) | [Matrices, Expressions, and Their Values](https://maokami.github.io/lean4-compiler-verification/chapter-01/index.html) | [C01-CALC](exercises/01/C01-CALC.lean) |
| 2 | [오류가 있는 평가와 왼쪽 우선](https://maokami.github.io/lean4-compiler-verification/ko/chapter-02/index.html) | [Evaluation with Errors and Left-to-Right Order](https://maokami.github.io/lean4-compiler-verification/chapter-02/index.html) | [C02-PROBE](exercises/02/C02-PROBE.lean) |
| 3 | [큰걸음 의미론과 규칙 귀납](https://maokami.github.io/lean4-compiler-verification/ko/chapter-03/index.html) | [Big-Step Semantics and Rule Induction](https://maokami.github.io/lean4-compiler-verification/chapter-03/index.html) | [C03-TRACE](exercises/03/C03-TRACE.lean) |
| 4 | [의미 동치와 재작성 규칙](https://maokami.github.io/lean4-compiler-verification/ko/chapter-04/index.html) | [Semantic Equivalence and Rewrite Rules](https://maokami.github.io/lean4-compiler-verification/chapter-04/index.html) | [C04-CONTEXT](exercises/04/C04-CONTEXT.lean) |
| 5 | [최적화기의 정확성: 순회, 보존, 정규형](https://maokami.github.io/lean4-compiler-verification/ko/chapter-05/index.html) | [Correctness of an Optimizer: Traversal, Preservation, Normal Forms](https://maokami.github.io/lean4-compiler-verification/chapter-05/index.html) | [C05-APPLY](exercises/05/C05-APPLY.lean) |
| 6 | [스택 기계와 순차 실행](https://maokami.github.io/lean4-compiler-verification/ko/chapter-06/index.html) | [A Stack Machine and Sequential Execution](https://maokami.github.io/lean4-compiler-verification/chapter-06/index.html) | [C06-OPERANDS](exercises/06/C06-OPERANDS.lean) |
| 7 | [코드 생성의 정확성](https://maokami.github.io/lean4-compiler-verification/ko/chapter-07/index.html) | [Correctness of Code Generation](https://maokami.github.io/lean4-compiler-verification/chapter-07/index.html) | [C07-PREDICT](exercises/07/C07-PREDICT.lean) |
| 8 | [모양 검사와 안전성](https://maokami.github.io/lean4-compiler-verification/ko/chapter-08/index.html) | [Shape Checking and Safety](https://maokami.github.io/lean4-compiler-verification/chapter-08/index.html) | [C08-INFER](exercises/08/C08-INFER.lean) |
| 9 | [작은걸음 기계 의미론](https://maokami.github.io/lean4-compiler-verification/ko/chapter-09/index.html) | [Small-Step Machine Semantics](https://maokami.github.io/lean4-compiler-verification/chapter-09/index.html) | [C09-TRACE](exercises/09/C09-TRACE.lean) |
| 10 | [앞·뒤 시뮬레이션과 정리의 사슬](https://maokami.github.io/lean4-compiler-verification/ko/chapter-10/index.html) | [Forward and Backward Simulation, and the Chain of Theorems](https://maokami.github.io/lean4-compiler-verification/chapter-10/index.html) | [C10-DIAGRAM](exercises/10/C10-DIAGRAM.lean) |

0장은 Lean 4 도구 상자이고, 제1부 식의 의미는 1–5장, 제2부 기계로 옮기기는 6–7장, 제3부 안전성과 시뮬레이션은 8–10장이다(Chapter 0 A Lean 4 Toolkit, Part 1 The Meaning of Expressions, Part 2 Translating to a Machine, Part 3 Safety and Simulation). 각 장의 Lean은 `ChapterNN.lean`이 가져오는 `ChapterNN/Core.lean` 한 파일에 책의 순서대로 모여 있다. 장마다 연습과 과제가 있고, 실습 ID `CNN-이름`이 시작 파일 `exercises/NN/CNN-이름.lean`과 검사 `checks/NN/CNN-이름.lean`을 가리킨다. 위 표는 장마다 첫 실습만 보인다. 나머지 ID는 장의 「연습」과 「과제」에 있다.

각 장에서 먼저 한국어 또는 English 본문의 예제를 실행한다. 문항 바로 아래의 명령은 편집할 새 사본과 검사 명령을 짝지어 둔다. 사본의 `sorry`를 채우거나 `done`에서 보고한 목표를 읽고 고친 다음 같은 검사에서 <code>PASS</code>를 확인한다. 시작 파일 그대로는 검사를 통과하지 못한다. 힌트는 문항 아래에 있고, 풀이는 같은 장 끝의 풀이 절에 있다. 문항의 풀이 링크로 바로 이동한다.

Both languages use the same Lean files and expected observations. From `pilot/`, choose a chapter number from 00 through 10. Run the guided file, copy a starter to a fresh filename and check your edits. An unchanged starter fails its check. Each chapter lists the copy and check commands for all its exercises. Hints sit under each problem, and each problem links to its solution at the end of the same chapter page.

```sh
n=01
lake build "Chapter$n"
lake env lean "Chapter$n/Core.lean"
cp -n "exercises/$n/C01-CALC.lean" My01Calc.lean
python3 check_exercise.py C01-CALC My01Calc.lean
```

명세와 증명을 먼저 공부하려는 독자는 자매 교재 [만들며 배우는 의존 타입](https://maokami.github.io/lean4-dependent-types/)을 참고할 수 있다. Readers can use the sister book [Dependent Types by Construction](https://maokami.github.io/lean4-dependent-types/) for optional preparation.
