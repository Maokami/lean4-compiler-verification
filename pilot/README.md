# Lean 4와 컴파일러 검증 · Lean 4 and Compiler Verification

처음에는 숫자 식의 값과 타입을 확인한다. 실습 프로젝트 Toy JAX에서는 작은 텐서 언어와 컴파일러를 만들며 재귀 함수를 쓰고 귀납 가설을 적용한다. 마지막에는 최적화와 코드 생성의 정리를 조합해 프로그램의 값과 오류가 보존됨을 증명한다.

Start by evaluating a numeral and inspecting a proof term. In the Toy JAX project you build a small tensor language and verify its compiler across six chapters, learning to define recursive functions, use induction hypotheses and compose correctness proofs.

## 첫 실행 · First session

저장소 루트에서 시작한다. Install elan and Python 3 first. With elan on your PATH, run the following commands from the repository root.

```sh
cd pilot
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install leanprover/lean4:v4.36.0
lean --version
lean Chapter01/First.lean
```

The four lines show a value, the type of a numerical expression, the type of an equality, and a proof with that equality as its type. 네 줄을 확인한 뒤 아래 1장으로 들어간다. [Lean 설치 / Install Lean](https://lean-lang.org/install/)

## 목차와 학생용 입력 · Chapters and student files

| 장 | 한국어 | English | 시작 파일 / Starter | 독립 전이 과제 / Workshop |
|---|---|---|---|---|
| 1 | [값, 타입, 증명](https://maokami.github.io/lean4-compiler-verification-public/ko/chapter-01/index.html) | [Values, types and proofs](https://maokami.github.io/lean4-compiler-verification-public/chapter-01/index.html) | [Chapter01/Start.lean](Chapter01/Start.lean) | [시계 / Clock](exercises/01/C01-WORKSHOP.lean) |
| 2 | [생성자, 함수, 오류](https://maokami.github.io/lean4-compiler-verification-public/ko/chapter-02/index.html) | [Constructors, functions and errors](https://maokami.github.io/lean4-compiler-verification-public/chapter-02/index.html) | [Chapter02/Start.lean](Chapter02/Start.lean) | [소포 / Parcels](exercises/02/C02-WORKSHOP.lean) |
| 3 | [구조적 귀납](https://maokami.github.io/lean4-compiler-verification-public/ko/chapter-03/index.html) | [Structural induction](https://maokami.github.io/lean4-compiler-verification-public/chapter-03/index.html) | [Chapter03/Start.lean](Chapter03/Start.lean) | [모빌 / Mobiles](exercises/03/C03-WORKSHOP.lean) |
| 4 | [의미를 보존하는 재작성](https://maokami.github.io/lean4-compiler-verification-public/ko/chapter-04/index.html) | [Rewriting under a semantic invariant](https://maokami.github.io/lean4-compiler-verification-public/chapter-04/index.html) | [Chapter04/Start.lean](Chapter04/Start.lean) | [가격표 / Price tags](exercises/04/C04-WORKSHOP.lean) |
| 5 | [Except로 실행 이어가기](https://maokami.github.io/lean4-compiler-verification-public/ko/chapter-05/index.html) | [Sequencing with Except](https://maokami.github.io/lean4-compiler-verification-public/chapter-05/index.html) | [Chapter05/Start.lean](Chapter05/Start.lean) | [좌석 / Seats](exercises/05/C05-WORKSHOP.lean) |
| 6 | [정확성 정리 합성](https://maokami.github.io/lean4-compiler-verification-public/ko/chapter-06/index.html) | [Composing correctness theorems](https://maokami.github.io/lean4-compiler-verification-public/chapter-06/index.html) | [Chapter06/Start.lean](Chapter06/Start.lean) | [실패한 컴파일 입력 / Failing source](exercises/06/C06-WORKSHOP.lean) |

각 장에서 먼저 한국어 또는 English 본문의 예제를 실행한다. 과제 번호 바로 아래의 명령은 편집할 새 사본과 검사 명령을 짝지어 둔다. <code>done</code>에서 보고한 목표를 읽고 사본을 고친 다음 같은 검사에서 <code>PASS</code>를 확인한다. 힌트는 과제 아래에 접혀 있고, 풀이는 같은 장 끝의 풀이 절에 있다. 과제의 풀이 링크로 바로 이동한다.

Both languages use the same Lean files and expected observations. From `pilot/`, choose a chapter number from 01 through 06. Run the guided example, copy the independent problem to a fresh filename and check your edits. The initial workshop check reports an unsolved goal. Each chapter also gives copy and check commands for its other exercises. Hints are folded under each exercise, and each exercise links to its solution at the end of the same chapter page.

```sh
n=01
lake build "Chapter$n"
lake env lean "Chapter$n/Start.lean"
cp -n "exercises/$n/C$n-WORKSHOP.lean" "My${n}Workshop.lean"
python3 check_exercise.py "C$n-WORKSHOP" "My${n}Workshop.lean"
```

명세와 증명을 먼저 공부하려는 독자는 접근 권한이 있으면 [명세와 증명의 기초편](https://github.com/Maokami/lean4-dependent-types)을 참고할 수 있다. Readers with access can use this private companion for optional preparation.
