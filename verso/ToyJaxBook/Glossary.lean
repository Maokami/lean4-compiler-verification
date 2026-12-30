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
  * Chapter 0 · [§0.4](chapter-00/index.html#ch00-propositions)
*
  * tactic
  * 전술
  * A step after `by` that changes the current goal, such as `rfl`, `exact` or `rw`.
  * Chapter 0 · [§0.4](chapter-00/index.html#ch00-propositions)
*
  * rewrite
  * 재작성
  * Replace a subterm that matches the left side of an equality by its right side, as `rw` does.
  * Chapter 1 · [Introduction](chapter-01/index.html#ch01)
*
  * matrix
  * 행렬
  * A row count, a column count and an integer entry for every pair of valid indices.
  * Chapter 1 · [§1.1](chapter-01/index.html#matrices-and-shapes)
*
  * shape
  * 모양
  * The pair of the row count and the column count of a matrix.
  * Chapter 1 · [§1.1](chapter-01/index.html#matrices-and-shapes)
*
  * transpose
  * 전치
  * The matrix whose entry (i, j) is entry (j, i) of the input. Its shape swaps the two lengths.
  * Chapter 1 · [Introduction](chapter-01/index.html#ch01)
*
  * compiler / compile
  * 컴파일러 / 컴파일
  * The function that turns an expression into stack instructions / applying that function.
  * Chapter 1 · [Introduction](chapter-01/index.html#ch01)
*
  * literal
  * 리터럴
  * An expression node that holds a matrix directly.
  * Chapter 1 · [§1.3](chapter-01/index.html#expressions-and-environments)
*
  * optimization / optimizer
  * 최적화 / 최적화기
  * A transformation that removes double transposes from an expression / the function that applies it.
  * Chapter 1 · [§1.8](chapter-01/index.html#fake-transpose)
*
  * counterexample
  * 반례
  * An input on which a candidate implementation and the intended one give different results.
  * Chapter 1 · [§1.8](chapter-01/index.html#fake-transpose)
*
  * environment
  * 환경
  * A function from input names to matrices. Evaluation looks up each input in it.
  * Chapter 1 · [§1.3](chapter-01/index.html#expressions-and-environments)
*
  * node / leaf / root
  * 마디 / 잎 / 뿌리
  * A position in an expression tree / a node without children / the node at the top of the tree.
  * Chapter 1 · [§1.3](chapter-01/index.html#expressions-and-environments)
*
  * goal
  * 목표
  * The proposition that remains to be proved at a point in a proof. Lean shows it after `⊢`.
  * Chapter 1 · [§1.6](chapter-01/index.html#matrices-in-lean)
*
  * constructor
  * 생성자
  * One way of building a value of an inductive type, such as a literal, an input, a transpose or an addition.
  * Chapter 1 · [§1.7](chapter-01/index.html#values-in-lean)
*
  * pattern matching
  * 패턴 매칭
  * Defining a function by giving one case for each constructor.
  * Chapter 1 · [§1.7](chapter-01/index.html#values-in-lean)
*
  * proof term
  * 증명 항
  * A term whose type is a proposition. Giving Lean such a term proves the proposition.
  * Chapter 1 · [§1.7](chapter-01/index.html#values-in-lean)
*
  * checker
  * 검사기
  * The script that runs your copy of an exercise against the exercise's Lean checks.
  * Chapter 1 · [Exercises](chapter-01/index.html#ch01-exercises)
*
  * scalar multiple
  * 스칼라곱
  * The expression a·e that multiplies every entry of e by the integer a; the homework adds it chapter by chapter.
  * Chapter 1 · [Homework](chapter-01/index.html#ch01-homework)
*
  * traversal
  * 순회
  * A function that visits every node of an expression tree, as the optimizer `walk` does, children first.
  * Chapter 1 · [Homework](chapter-01/index.html#ch01-homework)
*
  * evaluation / evaluator
  * 평가 / 평가기
  * Computing the matrix or error that an expression gives in an environment / the function `eval` that computes it.
  * Chapter 2 · [Introduction](chapter-02/index.html#ch02)
*
  * error
  * 오류
  * The failure value of an evaluation or a run, carried by `.error`.
  * Chapter 2 · [§2.2](chapter-02/index.html#results-and-errors)
*
  * first error
  * 첫 오류
  * The error an evaluation reports. Every addition evaluates its left operand first, and the first addition in that order whose shape check fails creates the error; the nodes above it only pass it on.
  * Chapter 2 · [§2.2](chapter-02/index.html#results-and-errors)
*
  * expression tree
  * 식 나무
  * An expression stored as a tree of constructors. It can be stored before its inputs are known.
  * Chapter 2 · [§2.1](chapter-02/index.html#addition-by-hand)
*
  * structural induction
  * 구조적 귀납
  * Proving a property of every expression by proving it for each constructor, using the property of its children.
  * Chapter 2 · [§2.5](chapter-02/index.html#earlier-expressions)
*
  * induction hypothesis
  * 귀납가정
  * In a proof by induction, the statement already assumed for the children of the current constructor.
  * Chapter 2 · [§2.5](chapter-02/index.html#earlier-expressions)
*
  * judgment
  * 판단
  * A claim such as ρ ⊢ e ⇓ R: in environment ρ the expression e evaluates to the result R. It holds when the rules derive it.
  * Chapter 3 · [§3.1](chapter-03/index.html#evaluation-rules)
*
  * evaluation rule
  * 평가 규칙
  * One of the inference rules of Definition 3.1 that say which result an expression has in an environment, success or error.
  * Chapter 3 · [§3.1](chapter-03/index.html#evaluation-rules)
*
  * derivation
  * 유도
  * A finite tree of rule applications whose root is the judgment it proves and whose subtrees prove the premises.
  * Chapter 3 · [§3.2](chapter-03/index.html#two-derivations)
*
  * inductive predicate
  * 귀납 술어
  * A predicate defined by rules, written in Lean as an `inductive` type in `Prop`. Its proofs are derivations.
  * Chapter 3 · [§3.3](chapter-03/index.html#evaluates-predicate)
*
  * determinism / totality
  * 결정성 / 전체성
  * Every expression has at most one result (determinism) and at least one result (totality) in each environment.
  * Chapter 3 · [§3.6](chapter-03/index.html#determinism-totality)
*
  * inversion
  * 역전
  * Reading a derivation backwards: from the shape of a judgment, recover which rule can end it and what its premises must be.
  * Chapter 3 · [§3.6](chapter-03/index.html#determinism-totality)
*
  * semantic equivalence
  * 의미 동치
  * e₁ ≈ e₂: in every environment the two expressions give the same matrix or the same first error.
  * Chapter 4 · [§4.1](chapter-04/index.html#same-result)
*
  * correctness
  * 정확성
  * The theorem that running compiled code gives the result of evaluating the source expression, including its error.
  * Chapter 7 · [§7.3](chapter-07/index.html#compile-stack)
*
  * rule induction
  * 규칙 귀납
  * Induction on a derivation, with one case for each rule and an induction hypothesis for each premise.
  * Chapter 3 · [§3.4](chapter-03/index.html#derivation-to-eval)
*
  * context
  * 문맥
  * An expression with one hole (`Ctx`); filling the hole with an expression gives a larger expression. In a Lean proof the word also names the variables and hypotheses above `⊢`.
  * Chapter 4 · [§4.5](chapter-04/index.html#contexts-and-steps)
*
  * congruence
  * 합동
  * The fact that replacing a subexpression by an equivalent one gives an equivalent expression.
  * Chapter 4 · [§4.3](chapter-04/index.html#rule-soundness)
*
  * shape mismatch
  * 모양 불일치
  * The error that an addition returns when its operands have different shapes. It records the left shape and then the right shape.
  * Chapter 4 · [Solution C04-PROBE](chapter-04/index.html#sol-C04-PROBE)
*
  * idempotence
  * 멱등성
  * Applying the optimizer a second time changes nothing: its output is a fixed point.
  * Chapter 5 · [§5.3](chapter-05/index.html#no-pair)
*
  * stack
  * 스택
  * The list of matrices that instructions read from and write to. The top of the stack comes first.
  * Chapter 6 · [§6.1](chapter-06/index.html#intermediate-values)
*
  * stack machine / VM
  * 스택 기계 / VM
  * The function that runs a list of instructions on a starting stack and returns the final stack or the first error.
  * Chapter 6 · [§6.1](chapter-06/index.html#intermediate-values)
*
  * instruction sequence
  * 명령열
  * A list of stack-machine instructions run one after another.
  * Chapter 6 · [§6.1](chapter-06/index.html#intermediate-values)
*
  * initial stack
  * 시작 스택
  * The stack a piece of code starts from. The correctness theorems hold for every initial stack.
  * Chapter 6 · [§6.1](chapter-06/index.html#intermediate-values)
*
  * instruction
  * 명령
  * One step of the stack machine, such as loading an input, pushing a literal, transposing or adding.
  * Chapter 6 · [§6.2](chapter-06/index.html#instruction-step)
*
  * stack underflow
  * 스택 부족
  * The machine error raised when an instruction needs more values than the stack holds.
  * Chapter 6 · [§6.2](chapter-06/index.html#instruction-step)
*
  * prefix / suffix
  * 앞부분 / 뒷부분
  * The instructions that run first / the instructions that run on the stack the prefix leaves behind. Chapter 6 also calls the suffix 후속 코드 (the code that follows).
  * Chapter 6 · [§6.4](chapter-06/index.html#run-append)
*
  * continuation
  * 후속 코드
  * The code k that runs after the generated code; Theorem 7.4 and Theorem 10.2 allow any continuation.
  * Chapter 6 · [§6.4](chapter-06/index.html#run-append)
*
  * preparation code
  * 준비 코드
  * Code p that runs before the generated code and leaves values on the stack.
  * Chapter 6 · [C06-PREPARE](chapter-06/index.html#C06-PREPARE)
*
  * code generation
  * 코드 생성
  * Translating an expression into an instruction sequence (Definition 7.1).
  * Chapter 7 · [Introduction](chapter-07/index.html#ch07)
*
  * shape environment
  * 모양 환경
  * A function that gives a shape to every name, written Γ. The shape check reads the shapes of the inputs from it.
  * Chapter 8 · [§8.1](chapter-08/index.html#shapes-before-running)
*
  * shape inference
  * 모양 추론
  * The function that computes the shape of an expression from a shape environment, or none when an addition meets two different shapes (Definition 8.1).
  * Chapter 8 · [§8.1](chapter-08/index.html#shapes-before-running)
*
  * shape judgment
  * 모양 판단
  * A claim Γ ⊢ e : s: in the shape environment Γ the expression e has the shape s. It holds when four rules derive it (Definition 8.2).
  * Chapter 8 · [§8.2](chapter-08/index.html#shape-rules)
*
  * safety
  * 안전성
  * The theorem that an expression that passes the shape check evaluates without error to a matrix of the inferred shape, in every environment that fits the shape environment (Theorem 8.6).
  * Chapter 8 · [Introduction](chapter-08/index.html#ch08)
*
  * completeness
  * 완전성
  * The converse of safety: an expression that evaluates to a matrix in a fitting environment passes the shape check with the shape of that matrix (Theorem 8.7).
  * Chapter 8 · [§8.5](chapter-08/index.html#completeness)
*
  * small-step machine semantics
  * 작은걸음 기계 의미론
  * A description of a machine's execution through transitions that each carry out one instruction.
  * Chapter 9 · [§9.2](chapter-09/index.html#machine-step)
*
  * machine state
  * 기계 상태
  * The remaining code and a stack, or a recorded machine error (Definition 9.1).
  * Chapter 9 · [§9.2](chapter-09/index.html#machine-step)
*
  * one machine step
  * 한 걸음
  * An allowed transition in a fixed environment from a state with an instruction to its successor (Definition 9.2).
  * Chapter 9 · [§9.2](chapter-09/index.html#machine-step)
*
  * finite chain of machine steps
  * 여러 걸음
  * A sequence of zero or more consecutive machine steps in the same environment (Definition 9.3).
  * Chapter 9 · [§9.3](chapter-09/index.html#machine-star)
*
  * final machine state
  * 최종 상태
  * A state with empty code or a recorded failure (Definition 9.4).
  * Chapter 9 · [§9.4](chapter-09/index.html#final-states)
*
  * simulation diagram
  * 시뮬레이션 그림
  * A commuting picture matching a source evaluation derivation to a finite chain of machine steps ending in a matching state.
  * Chapter 10 · [§10.1](chapter-10/index.html#simulation-diagram)
*
  * source-to-machine correspondence
  * 소스 결과와 기계 상태의 대응
  * The relation Matches k s R σ pairing a successful source matrix with ⟨k, m :: s⟩ and a source error with fail(eval(d)) (Definition 10.1).
  * Chapter 10 · [§10.1](chapter-10/index.html#simulation-diagram)
*
  * forward simulation theorem
  * 앞으로 시뮬레이션
  * The theorem that every source evaluation derivation yields a finite machine step chain to a matching state (Theorem 10.2).
  * Chapter 10 · [§10.2](chapter-10/index.html#forward-simulation)
*
  * backward simulation from determinism
  * 뒤로 시뮬레이션
  * The theorem that every completed machine chain of generated code reflects a valid source derivation, derived from forward simulation and machine determinism (Theorem 10.3).
  * Chapter 10 · [§10.3](chapter-10/index.html#backward-simulation)
*
  * compiler theorem chain
  * 정리의 사슬
  * The end-to-end theorem combining shape checking, optimization, code generation and forward simulation into one small-step guarantee (Theorem 10.5).
  * Chapter 10 · [§10.4](chapter-10/index.html#theorem-chain)
:::
