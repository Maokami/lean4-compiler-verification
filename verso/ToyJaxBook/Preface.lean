import VersoManual

open Verso.Genre Manual

#doc (Manual) "Preface" =>
%%%
tag := "preface"
file := "preface"
number := false
%%%

An array compiler rewrites a program several times before the program runs, and a single wrong rewrite can change the numbers in the result without any error message. This book builds a small compiler for matrix expressions and proves, with proofs that Lean 4 checks, that its rewrites and its translation keep every result.

# Why compiler verification
%%%
tag := "preface-why"
%%%

A compiler for array programs does far more than translate. It removes operations that cancel, fuses loops, reorders computations and finally emits instructions for a machine. Each of these steps is itself a program that takes a program apart and builds another one. Tests run the compiled program on a handful of inputs. They cannot run it on every input, and a rewrite that is wrong only for inputs of one particular shape can pass every test that its authors thought of.

A verified compiler comes with a proof instead. The best-known example is CompCert, a C compiler whose proof, checked by a machine, says that the generated code does what the source program says whenever the source program has a defined meaning. When researchers generated random C programs to hunt for miscompilations, they found wrong-code bugs in every other compiler they tested and none in the verified parts of CompCert. That is the promise this book makes on a small scale: when the compiler produces code, the code computes what the source expression computes, and when the source fails, the code fails with the same first error.

# What this book builds
%%%
tag := "preface-builds"
%%%

The language of this book is called Toy JAX. Its values are matrices of integers, and its expressions are built from four forms: a literal matrix, the name of an input, a transpose and an addition. The expression that accompanies us through every chapter is $`E=T(T(x+⟨B⟩))`. It adds the literal matrix $`B` to the input named $`x` and transposes the sum twice.

Two inputs make $`E` interesting. $`A` has two rows and three columns, and $`D` has three rows and one column; $`B` is the 2×3 matrix whose entries are all 1. When $`x` is $`A`, the shapes agree, the sum is a 2×3 matrix, and the two transposes return it unchanged. When $`x` is $`D`, the addition fails, because a 3×1 matrix cannot be added to a 2×3 matrix. A compiler for $`E` must respect both outcomes: on $`A` it must produce the sum, and on $`D` it must report the same failure. Over the chapters the book defines the value of $`E`, an optimizer that deletes the two transposes, and a translation of the optimized expression into instructions for a stack machine.

Toy JAX borrows its name from JAX, but it is much smaller. JAX traces a Python function into an intermediate program called a jaxpr, lowers it to StableHLO and hands it to the XLA compiler. Its arrays have any number of dimensions and usually hold floating-point numbers, and its addition broadcasts arrays of different shapes. Toy JAX keeps only two-dimensional integer matrices, refuses to add matrices of different shapes and has no multiplication. An expression of Toy JAX plays the part of a jaxpr, the optimizer plays the part of one simplification pass, and the stack machine stands in for a target that is far simpler than any real device.

# What this book proves and what it does not
%%%
tag := "preface-proves"
%%%

The main results form a chain. The shape-checked links hold for every environment whose matrices have the shapes that the check assumes, and the others hold for every choice of input matrices.

:::table +header
*
  * Step
  * Guarantee
  * Theorem and Lean name
*
  * Shape checking
  * An expression that passes the shape check evaluates without error to a matrix of the inferred shape, and so does the code of its optimized form.
  * Theorem 8.6, `safety`, and Corollary 8.10, `compiled_safe`
*
  * Optimization
  * The optimized expression has the same value or the same first error as the original.
  * Theorem 5.3, `opt_equiv`
*
  * Code generation
  * The generated code, started on any stack, pushes the value of the expression or stops with its first error.
  * Theorem 7.2, `compile_stack`
*
  * Both, followed by any code
  * The code of the optimized expression, followed by any further instructions, behaves as the source expression followed by those instructions.
  * Theorem 7.4, `optimized_after`
*
  * Machine steps
  * The interpreter's stack or error corresponds to a chain of machine steps. All chains from the same starting state that finish reach the same final state.
  * Theorem 9.8, `run_ok_iff` and `run_error_iff`, and Corollary 9.9, `MStar.final_unique`
*
  * Simulation and end-to-end chain
  * Forward and backward simulation connect source derivations to machine step chains, and shape checking, optimization, code generation and small-step execution compose into one theorem.
  * Theorems 10.2, 10.3 and 10.5, `forward`, `backward` and `pipeline`
:::

A proof covers exactly the definitions it is about. This book does not prove that optimized code runs faster, because it defines no cost. It does not treat floating-point numbers, matrix multiplication, variables bound inside an expression or the allocation of registers, and it says nothing directly about JAX or XLA. Lean checks that each proof is correct for the definitions that the book states; whether those definitions describe the compiler you have in mind is a question that you answer by reading them.

# Readers and prerequisites
%%%
tag := "preface-readers"
%%%

The book is written for readers who have written programs with functions and lists in some language. You do not need to know Lean: Chapter 0 introduces every part of Lean that the later chapters use. You do not need a course on compilers either. Proofs by induction appear from Chapter 2 on and are explained when they first appear.

The sister book [Dependent Types by Construction](https://maokami.github.io/lean4-dependent-types/) teaches Lean through a type checker. It is optional here. If you have read it, you can move quickly through Chapter 0 and through the evaluation rules at the start of Chapter 3.

# Roadmap
%%%
tag := "preface-roadmap"
%%%

Chapter 0 comes first. The other chapters form three parts: Part 1 gives expressions their meaning and optimizes them, and Part 2 translates them into instructions for a machine. Part 3 reads the first two parts again, from static shape checking through small-step execution to simulation and the completed chain.

:::table +header
*
  * Chapter
  * Question
  * Main result
*
  * 0. A Lean 4 Toolkit: Defining and Proving
  * What do we need to state a definition and have Lean check its properties?
  * Theorem 0.4, `totalEntries_append`
*
  * 1. Matrices, Expressions, and Their Values
  * May a compiler delete two transposes before it sees the input?
  * Theorem 1.5, `value_trans_trans`
*
  * 2. Evaluation with Errors and Left-to-Right Order
  * When an addition fails, which error is the result of the expression?
  * Theorem 2.5, `eval_embed`
*
  * 3. Big-Step Semantics and Rule Induction
  * Do the evaluation rules give the same results as the evaluator?
  * Theorems 3.2 and 3.3, `evaluates_iff`
*
  * 4. Semantic Equivalence and Rewrite Rules
  * Which rewrites keep both the value and the first error?
  * Theorem 4.5, `Rewrites.sound`
*
  * 5. Correctness of an Optimizer: Traversal, Preservation, Normal Forms
  * Can one traversal erase every pair of transposes and keep the result?
  * Theorem 5.3, `opt_equiv`
*
  * 6. A Stack Machine and Sequential Execution
  * Where do intermediate values live when a tree is read as one line of instructions?
  * Theorem 6.3, `run_append`
*
  * 7. Correctness of Code Generation
  * Does the generated code keep the promise of the source, whatever code follows it?
  * Theorem 7.4, `optimized_after`
*
  * 8. Shape Checking and Safety
  * Can we tell from the shapes of the inputs alone that an expression evaluates without error?
  * Theorem 8.6, `safety`
*
  * 9. Small-Step Machine Semantics
  * What can we prove by following the machine one instruction at a time?
  * Theorem 9.8, `run_ok_iff` and `run_error_iff`
*
  * 10. Forward and Backward Simulation, and the Chain of Theorems
  * How do forward and backward simulation connect source derivations to small-step machine chains, and what does the completed chain guarantee?
  * Theorems 10.2, 10.3 and 10.5, `forward`, `backward` and `pipeline`
:::

Chapters 1–5 develop expressions, evaluation, rewriting and optimization, and Chapters 6–7 define the machine and connect it to the optimized expressions. Chapters 8–10 carry the shape guarantee to generated code, describe machine execution one step at a time, and close the book with forward simulation, backward simulation and the end-to-end chain.

# How the chapters are organized
%%%
tag := "preface-reading"
%%%

Every chapter begins with a short card that names what the chapter does, what it needs and what comes next. A question follows, and the rest of the chapter answers it. A section usually moves from a calculation by hand to a definition or a theorem, then to a proof on paper, and then to the same definition and proof in Lean. Definitions, lemmas, theorems and corollaries share one numbering within a chapter, so Theorem 3.2 follows Definition 3.1.

Code in the text is real Lean. Each name in code font, such as `opt_equiv`, is a declaration that Lean has checked, and the page of Lean sources lists them chapter by chapter. Expected outputs printed under a block are the outputs that Lean produced when the book was built.

Exercises and homework come after the last section of each chapter, and each problem has an identifier such as C00-EVAL. Stars rate the effort: ★ asks for a calculation or a check by `rfl` or `decide`, ★★ for a proof with a few cases, and ★★★ for an induction proof written from scratch. The solutions are collected at the end of the chapter.

# Setting up Lean
%%%
tag := "preface-setup"
%%%

There are three ways to run the code of this book.

1. In the browser. The code of Chapter 0 needs nothing but Lean, so you can paste it into the [online Lean editor](https://live.lean-lang.org/) and see the same outputs. When the home page of this book shows the button “Open Lean in your browser”, it opens an editor that already has the files of every chapter.
1. On your own computer. Install Lean by following the [official guide](https://lean-lang.org/install/), and install Python 3 for the check command. Download practice.zip from the [practice files](practice/index.html) and extract it into an empty folder. The commands below enter the practice folder, build it once and run the file of Chapter 0.
1. In GitHub Codespaces. The page of [Lean sources](lean/index.html) has a button that opens the book's repository with Lean already installed. You need a GitHub account.

```
cd pilot
lake build
lake env lean Chapter00/Core.lean
```

The practice folder is the folder `pilot` inside practice.zip. Each exercise has a starter file, which contains the statements to prove with `sorry` in place of the proofs, and a check command, which tells you whether your copy of the starter file passes. Each exercise shows the two commands that copy its starter file and run its check command.

Lean code uses a few symbols that are not on the keyboard. In the online editor and in VS Code you type a backslash and a short name, and the editor replaces them with the symbol.

:::table +header
*
  * Type
  * To get
*
  * `\to`
  * `→`
*
  * `\and`, `\or`, `\not`
  * `∧`, `∨`, `¬`
*
  * `\ex`, `\iff`
  * `∃`, `↔`
*
  * `\<`, `\>`
  * `⟨`, `⟩`
*
  * `\1`, `\2`
  * `₁`, `₂`
:::

# Further reading
%%%
tag := "preface-further"
%%%

These sources go further than this book. Each chapter adds its own list.

* Xavier Leroy, [_The Formal Verification of Compilers_](https://xavierleroy.org/courses/DSSS-2017/slides.pdf), lecture slides, DeepSpec Summer School, 2017. The stack machine and the proof of its compiler in Chapters 6 and 7 follow these lectures.
* Xavier Leroy, “Formal verification of a realistic compiler”, _Communications of the ACM_ 52(7), 2009. The account of CompCert.
* Anne Baanen, Alexander Bentkamp, Jasmin Blanchette, Xavier Généreux, Johannes Hölzl and Jannis Limperg, [_The Hitchhiker's Guide to Logical Verification_](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf), 2026 desktop edition. A Lean course on proofs about programs and programming languages.
* Jeremy Avigad, Leonardo de Moura, Soonho Kong and Sebastian Ullrich, [_Theorem Proving in Lean 4_](https://lean-lang.org/theorem_proving_in_lean4/). The reference for the logic and the tactics of Lean.
