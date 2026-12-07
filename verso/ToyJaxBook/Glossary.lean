import VersoManual

open Verso.Genre Manual

#doc (Manual) "Glossary" =>
%%%
tag := "glossary"
file := "glossary"
number := false
%%%

Each row gives an English term, the Korean equivalent used in the Korean edition, its meaning in this book and a link to its first use. Lean names such as `Except`, `rfl` and `rw` stay in English in both editions.

:::table +header
*
  * English
  * Korean
  * Meaning
  * First use
*
  * proposition
  * 명제
  * A statement that may be true or false; a proof is a term of its type. In Lean an equality such as `2 + 3 = 5` is a proposition of type `Prop`, and so is `2 + 3 = 6`, which has no proof.
  * Chapter 1 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * proof term
  * 증명 항
  * A term whose type is a proposition. Giving Lean such a term proves the proposition.
  * Chapter 1 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * definitionally equal
  * 정의적으로 같다
  * Said of two expressions that compute to the same expression. `rfl` proves an equality between them.
  * Chapter 1 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * goal
  * 목표
  * The proposition that remains to be proved at a point in a proof. Lean shows it after `⊢`.
  * Chapter 1 · [Goals](chapter-01/index.html#ch01)
*
  * context
  * 문맥
  * The variables and hypotheses above `⊢` that the rest of the proof may use.
  * Chapter 1 · [Goals](chapter-01/index.html#ch01)
*
  * tactic
  * 전술
  * A step after `by` that changes the current goal, such as `rfl`, `exact` or `rw`.
  * Chapter 1 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * rewrite
  * 재작성
  * Replace a subterm that matches the left side of an equality by its right side, as `rw` does.
  * Chapter 1 · [C01-TRANSFER](chapter-01/index.html#C01-TRANSFER)
*
  * matrix
  * 행렬
  * A row count, a column count and an integer entry for every pair of valid indices.
  * Chapter 1 · [§1.2](chapter-01/index.html#ch01-s2)
*
  * shape
  * 모양
  * The pair of the row count and the column count of a matrix.
  * Chapter 1 · [§1.2](chapter-01/index.html#ch01-s2)
*
  * transpose
  * 전치
  * The matrix whose entry (i, j) is entry (j, i) of the input. Its shape swaps the two lengths.
  * Chapter 1 · [§1.2](chapter-01/index.html#ch01-s2)
*
  * checker
  * 검사기
  * The script that runs your copy of an exercise against the exercise's Lean checks.
  * Chapter 1 · [C01-CALC](chapter-01/index.html#C01-CALC)
*
  * expression tree
  * 식 나무
  * An expression stored as a tree of constructors. It can be stored before its inputs are known.
  * Chapter 1 · [§1.5](chapter-01/index.html#ch01-s5)
*
  * environment
  * 환경
  * A function from input names to matrices. Evaluation looks up each input in it.
  * Chapter 1 · [§1.5](chapter-01/index.html#ch01-s5)
*
  * compiler / compile
  * 컴파일러 / 컴파일
  * The function that turns an expression into stack instructions / applying that function.
  * Chapter 1 · [Introduction](chapter-01/index.html#ch01)
*
  * correctness
  * 정확성
  * The theorem that running compiled code gives the result of evaluating the source expression, including its error.
  * Chapter 1 · [Introduction](chapter-01/index.html#ch01)
*
  * constructor
  * 생성자
  * One way of building a value of an inductive type, such as a literal, an input, a transpose or an addition.
  * Chapter 2 · [Introduction](chapter-02/index.html#ch02)
*
  * pattern matching
  * 패턴 매칭
  * Defining a function by giving one case for each constructor.
  * Chapter 2 · [Introduction](chapter-02/index.html#ch02)
*
  * node / leaf / root
  * 마디 / 잎 / 뿌리
  * A position in an expression tree / a node without children / the node at the top of the tree.
  * Chapter 2 · [Introduction](chapter-02/index.html#ch02)
*
  * literal
  * 리터럴
  * An expression node that holds a matrix directly.
  * Chapter 2 · [§2.1](chapter-02/index.html#ch02-s1)
*
  * evaluation / evaluator
  * 평가 / 평가기
  * Computing the matrix or error that an expression gives in an environment / the function `eval` that computes it.
  * Chapter 2 · [§2.2](chapter-02/index.html#ch02-s2)
*
  * error
  * 오류
  * The failure value of an evaluation or a run, carried by `.error`.
  * Chapter 2 · [§2.2](chapter-02/index.html#ch02-s2)
*
  * shape mismatch
  * 모양 불일치
  * The error that an addition returns when its operands have different shapes. It records the left shape and then the right shape.
  * Chapter 2 · [§2.3](chapter-02/index.html#ch02-s3)
*
  * counterexample
  * 반례
  * An input on which a candidate implementation and the intended one give different results.
  * Chapter 2 · [C02-PROBE](chapter-02/index.html#C02-PROBE)
*
  * induction hypothesis
  * 귀납 가설
  * In a proof by induction, the statement already assumed for the children of the current constructor.
  * Chapter 3 · [Introduction](chapter-03/index.html#ch03)
*
  * structural induction
  * 구조적 귀납
  * Proving a property of every expression by proving it for each constructor, using the property of its children.
  * Chapter 3 · [Introduction](chapter-03/index.html#ch03)
*
  * optimization / optimizer
  * 최적화 / 최적화기
  * A transformation that removes double transposes from an expression / the function that applies it.
  * Chapter 4 · [Introduction](chapter-04/index.html#ch04)
*
  * instruction
  * 명령
  * One step of the stack machine, such as loading an input, pushing a literal, transposing or adding.
  * Chapter 5 · [Introduction](chapter-05/index.html#ch05)
*
  * stack
  * 스택
  * The list of matrices that instructions read from and write to. The top of the stack comes first.
  * Chapter 5 · [Introduction](chapter-05/index.html#ch05)
*
  * stack machine / VM
  * 스택 기계 / VM
  * The function that runs a list of instructions on a starting stack and returns the final stack or the first error.
  * Chapter 5 · [Introduction](chapter-05/index.html#ch05)
*
  * prefix / suffix
  * 앞부분 / 뒷부분
  * The instructions that run first / the instructions that run on the stack the prefix leaves behind. Chapter 6 also calls the suffix 후속 코드 (the code that follows).
  * Chapter 5 · [Introduction](chapter-05/index.html#ch05)
:::
