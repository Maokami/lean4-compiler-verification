import VersoManual
import ToyJaxBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "Preface" =>
%%%
tag := "preface"
file := "preface"
number := false
%%%

An array compiler rewrites a tensor program several times before a single matrix entry is read, and one wrong rewrite can silently alter numerical outputs or erase a shape-mismatch diagnostic without any warning. This book builds a complete verified compiler pipeline for matrix expressions and proves, with proofs checked by Lean 4's kernel, that every optimization and lowering pass preserves exact observable behavior.

# Why compiler verification
%%%
tag := "preface-why"
%%%

A compiler for array and tensor programs does far more than translate syntax. Before execution begins, it infers intermediate shapes, removes algebraic operations that cancel (such as double transposes), reorders subexpressions, and lowers expression trees into flat sequences of machine instructions. Each compiler pass is itself a program manipulating programs — and four subtle failure modes plague real compiler passes:

1. *Silent wrong-value bugs*: a pass that drops an odd transpose (`badDrop`, Chapter 5) or miswires matrix coordinates (`fakeTranspose`, Chapter 1) produces arrays of the expected dimensions filled with wrong numbers.
2. *Silent error erasure*: folding `0 · e` into a zero-matrix constant (`C05-SCALE`) or duplicating the left child of an addition (`dupLeft`, Chapter 4) turns an ill-shaped expression that ought to fail into a run that quietly succeeds.
3. *Observable evaluation-order drift*: emitting code for the right operand of an addition before the left (`rightFirst`, Chapter 7) changes which shape mismatch is reported on expressions like `competing = (x + y) + (T(x) + y)`.
4. *Target nondeterminism*: even when a compiler pass satisfies forward simulation, a stray nondeterministic transition in the target machine (`FlipStep`, Chapter 10) breaks backward simulation and permits outputs no source evaluation allows.

Testing runs a compiled program on finitely many shapes and matrices; a rewrite that miscompiles only one corner shape passes every test its author wrote. A *verified compiler* ships with a machine-checked theorem instead. When researchers fuzz-tested C compilers with Csmith, they uncovered wrong-code bugs in every unverified compiler tested and zero in the verified passes of CompCert. This book constructs that exact CompCert-style verification architecture on a self-contained tensor compiler in Lean 4.

# What this book builds
%%%
tag := "preface-builds"
%%%

The source language of this book is called *Toy JAX*. Its runtime values are two-dimensional integer matrices (`Matrix`), and its expressions (`Expr`) have four constructors: a literal matrix $`\langle m \rangle`, an input variable $`x`, a transpose $`T(e)`, and an addition $`l + r`. One recurring expression accompanies us across every chapter from Chapter 1 to Chapter 10:

$$`E \;=\; T(T(x + \langle B \rangle)).`

Two concrete input environments make $`E` expose both sides of a compiler's contract. Let $`A` and $`B` have shape $`2\times 3` (with every entry of $`B` equal to $`1`) and let $`D` have shape $`3\times 1`:

* In $`\rho_A` ($`x \mapsto A`), the shapes agree ($`2\times 3 = 2\times 3`), the sum $`S = A + B` has shape $`2\times 3`, and the two outer transposes return $`\tau(\tau(S)) = S` unchanged.
* In $`\rho_D` ($`x \mapsto D`), the addition meets $`3\times 1` and $`2\times 3` and fails with the ordered first error $`\mathrm{mismatch}(3\times 1,\, 2\times 3)`.

Every pass we build — the bottom-up transpose-cancelling optimizer `opt`, the stack-machine code generator `compile`, the static shape checker `shapeOf` / `HasShape`, and the small-step machine `MStep` / `MStar` — must honor both outcomes. Toy JAX is intentionally compact compared to production JAX/StableHLO/XLA (which support arbitrary-rank floating-point tensors, broadcasting, operator fusion, and accelerator memory hierarchies), yet each module of Toy JAX corresponds 1:1 to a real stage: `shapeOf` to `jax.eval_shape`, `Expr` to a `jaxpr`, `opt` to an XLA algebraic simplifier pass, and `compile` to instruction lowering.

# What this book proves and what it does not
%%%
tag := "preface-proves"
%%%

Across Chapters 1–10 we climb a *semantics and compiler ladder* in which each representation answers a question the previous representation could not express. *Table P.1* summarizes all five semantic rungs and the bridge theorems connecting them.

:::table +header
*
  * Rung (Table P.1)
  * Judgment / Function
  * Why we climb to this rung
  * Core bridge theorem (`Lean 4`)
*
  * 1. Total denotational evaluator (Ch 1)
  * `value ρ e : Matrix`
  * Isolates coordinate involution $`\tau(\tau(m)) = m` without error plumbing.
  * Theorem 1.5 (`transpose_twice`, `value_trans_trans`)
*
  * 2. Left-first error evaluator (Ch 2)
  * `eval ρ e : Except EvalError Matrix`
  * Models runtime shape checks and fixes deterministic left-to-right first-error propagation.
  * Lemma 2.3 (`addMatrices_ok/mismatch`), Theorem 2.5 (`eval_embed`)
*
  * 3. Big-step relational semantics (Ch 3)
  * $`\rho \vdash e \Downarrow R` (`Evaluates`)
  * Unlocks rule induction and derivation inversion (`cases h`) for relational simulation proofs.
  * Theorems 3.2–3.3 (`evaluates_iff`), Corollary 3.4 (`evaluates_deterministic`)
*
  * 4. Observational rewriting & static shapes (Ch 4–5, 8)
  * $`u \approx v`, `opt`, $`\Gamma \vdash e : sh` (`HasShape`)
  * Proves `opt` preserves all observations, reaches `NoPair` normal form, and preserves static shapes that rule out runtime errors.
  * Theorems 4.5 (`Rewrites.sound`), 5.3 (`opt_equiv`), 5.5 (`opt_normal`), 8.6 (`safety`), 8.9 (`opt_hasShape`)
*
  * 5. Stack machine & small-step simulation (Ch 6–7, 9–10)
  * `run`, `compile`, $`\sigma \to_\rho^* \tau` (`MStar`), `Matches`
  * Lowers trees to linear instructions preserving caller stack frames $`s` and continuations $`k`, then connects source derivations to deterministic small-step runs in both directions.
  * Theorems 6.3 (`run_append`), 7.2 (`compile_stack`), 7.4 (`optimized_after`), 9.8 (`run_ok_iff`), 10.2 (`forward`), 10.3 (`backward`), 10.5 (`pipeline`)
:::

At the summit of Chapter 10, five independently verified module theorems snap together into the seven-line end-to-end compiler theorem (`pipeline`, Theorem 10.5):

:::annotatedFormula
$`\mathrm{Fits}\ \Gamma\ \rho \;\land\; (\Gamma \vdash e : sh) \;\Longrightarrow\; \exists m,\; \mathrm{eval}\ \rho\ e = \mathrm{ok}(m) \;\land\; \mathrm{shape}(m) = sh \;\land\; \langle G(\mathrm{opt}(e)) \mathbin{+\!+} k,\, s\rangle \to_\rho^* \langle k,\, m :: s\rangle`

*Shape preservation & safety (`opt_hasShape` → `safety`)*: static shape checking on $`e` transfers to $`\mathrm{opt}(e)` and guarantees an error-free matrix $`m` of shape $`sh` in every fitting environment $`\rho`.

*Optimizer soundness (`opt_equiv`)*: identifies the matrix $`m` of $`\mathrm{opt}(e)` with the exact value of the unoptimized source expression $`e`.

*Big-step bridge & forward simulation (`eval_has_derivation` → `forward`)*: converts the evaluation equation into a big-step derivation and steps the compiled instructions $`G(\mathrm{opt}(e))` cleanly to the caller continuation $`k` above the untouched stack $`s`, reaching $`\langle k, m :: s \rangle` (uniquely when $`k = []`, by `MStar.final_unique`).
:::

Equally important is stating what this proof does *not* claim. Because we assign no execution-time or memory-cost model, Lean does not prove that `opt e` runs faster than `e`. Nor does Toy JAX model IEEE-754 floating-point non-associativity, broadcasting, matrix multiplication, register allocation, or physical CPU/GPU silicon. Lean guarantees that every theorem follows deductively from our definitions (using at most Lean's standard propositional extensionality axiom `propext`); inspecting the definitions themselves remains the human specification audit.

# Readers, prerequisites, and four reading paths
%%%
tag := "preface-readers"
%%%

If you have written recursive functions over lists or trees in any programming language, you have all the background required. Prior knowledge of Lean 4 or compiler construction is not assumed: Chapter 0 builds the entire Lean 4 tactic toolkit from scratch, and structural and rule induction are taught step by step starting in Chapters 2 and 3.

Depending on your background and goal, choose one of four reading paths:

:::table +header
*
  * Reading path
  * Chapters to read
  * Focus and recommended exercises
*
  * *1. Lean-Zero Fast Start*
  * Ch 0 → Part 1 Intro → Ch 1–5
  * Learn Lean 4 types, `Prop`, and tactics (`rfl`, `rw`, `simp`, `omega`, `induction`, `cases`) and verify a complete normalizing expression optimizer (`opt_equiv` + `opt_normal`).
*
  * *2. Optimizer & Rewriting Engineer*
  * Ch 0 (skim) → Ch 1–5 → Ch 8
  * Focus on observational equivalence ($`u \approx v`), context congruence (`Ctx`), algebraic pass decomposition (`walk`), normal-form invariants (`NoPair`), error-erasure bugs, and static shape preservation (`opt_hasShape`).
*
  * *3. Backend & Simulation Engineer*
  * Ch 0 (skim) → Ch 3 → Part 2 (Ch 6–7) → Part 3 (Ch 9–10)
  * Focus on stack-frame suffix invariance (`compile_stack`), continuation composition (`optimized_after`), small-step determinism (`MStar.final_unique`), and CompCert-style forward-to-backward simulation (`forward`, `backward`, `pipeline`).
*
  * *4. Post-`programming-languages` Appendix A Deep Dive*
  * Table P.1 → Ch 2, Ch 4–5, Ch 7–10
  * Designed for readers who completed Appendix A of [*Programming Languages*](https://maokami.github.io/programming-languages/) (IMP compilation). Contrast total arithmetic compilation with partial tensor shape errors, normal-form rewriting, static shape safety, and explicit nondeterministic counterexamples (`FlipStep`, `NdStep`) breaking backward simulation.
:::

The companion textbook [*Dependent Types by Construction*](https://maokami.github.io/lean4-dependent-types/) teaches dependent type checking in Lean 4 and pairs naturally with Chapter 8's static shape judgment.

# Roadmap
%%%
tag := "preface-roadmap"
%%%

Chapter 0 comes first as an unnumbered Lean 4 toolkit. The ten numbered chapters are organized into three parts, each opened by an unnumbered Part Introduction detailing its module contracts and proof techniques:

* *[Part 1 — Meaning of Tensor Expressions and a Verified Optimizer](part-1/index.html)* (Chapters 1–5)
* *[Part 2 — A Stack Machine and Verified Code Generation](part-2/index.html)* (Chapters 6–7)
* *[Part 3 — Shape Safety, Small-Step Machine, and Simulation](part-3/index.html)* (Chapters 8–10)

:::table +header
*
  * Chapter
  * Guiding question
  * Main theorem (`Lean 4`)
*
  * [0. A Lean 4 Toolkit: Defining and Proving](chapter-00/index.html)
  * How do computation (`#eval`) and universal kernel proof (`theorem`) work together in Lean 4?
  * Theorem 0.4, `totalEntries_append`
*
  * [1. Matrices, Expressions, and Their Values](chapter-01/index.html)
  * May a compiler delete two adjacent transposes before seeing the runtime matrix?
  * Theorem 1.5, `transpose_twice` / `value_trans_trans`
*
  * [2. Evaluation with Errors and Left-to-Right Order](chapter-02/index.html)
  * When multiple additions fail with different mismatches, which error is observable?
  * Lemma 2.3 & Theorem 2.5, `addMatrices_mismatch`, `eval_embed`
*
  * [3. Big-Step Semantics and Rule Induction](chapter-03/index.html)
  * Do inductive big-step rules derive the exact same results as the recursive evaluator?
  * Theorems 3.2–3.3, `evaluates_iff`
*
  * [4. Semantic Equivalence and Rewrite Rules](chapter-04/index.html)
  * Which local rewrites inside arbitrary expression contexts preserve both values and first errors?
  * Theorem 4.5, `Rewrites.sound`
*
  * [5. Correctness of an Optimizer: Traversal, Preservation, Normal Forms](chapter-05/index.html)
  * Can one bottom-up pass erase every transpose pair while preserving every observation?
  * Theorems 5.3 & 5.5, `opt_equiv`, `opt_normal`
*
  * [6. A Stack Machine and Sequential Execution](chapter-06/index.html)
  * How do flat instruction lists compose sequentially over a shared operand stack?
  * Theorem 6.3, `run_append`
*
  * [7. Correctness of Code Generation](chapter-07/index.html)
  * Why must code generation preserve every caller stack suffix and continuation?
  * Theorems 7.2 & 7.4, `compile_stack`, `optimized_after`
*
  * [8. Shape Checking and Safety](chapter-08/index.html)
  * Can input shapes alone guarantee error-free evaluation and machine execution?
  * Theorem 8.6 & Corollary 8.10, `safety`, `compiled_safe`
*
  * [9. Small-Step Machine Semantics](chapter-09/index.html)
  * How do single-instruction transitions expose intermediate states and unique final endpoints?
  * Theorem 9.8 & Corollary 9.9, `run_ok_iff`, `MStar.final_unique`
*
  * [10. Forward and Backward Simulation, and the Chain of Theorems](chapter-10/index.html)
  * How does machine determinism invert forward simulation into backward simulation and close the pipeline?
  * Theorems 10.2, 10.3 & 10.5, `forward`, `backward`, `pipeline`
:::

# How each chapter is structured
%%%
tag := "preface-reading"
%%%

Every chapter follows a consistent six-stage pedagogical architecture designed so you never meet an abstract Lean proof before seeing the concrete calculation and invariant behind it:

1. *Chapter orientation & key terms*: a three-item *Chapter Guide* (_In this chapter_, _Prerequisites_, _Next_), a one-line Lean module and exercise summary, and a 4-column *Key Terms* card (_Term | Symbol | Meaning | First use_).
2. *Concrete matrix hand-trace & diagram*: an explicit calculation on $`2\times 3` and $`3\times 1` matrices ($`A, B, D, S`), paired with a bilingual accessible diagram (including interactive step-by-step stack and simulation traces in Chapters 6, 7, and 10) and an *annotated judgment formula* breaking down each symbol.
3. *Explicit proof strategy before proofs*: before every major theorem, a *Proof strategy* paragraph explains which induction principle is chosen and *why* the induction hypothesis must be strengthened (for example, quantifying over an arbitrary caller stack $`s` or continuation $`k`).
4. *Concept-pair comparison table*: every chapter contrasts two easily confused concepts side by side (such as `#eval` vs `theorem`, syntax vs semantics, `eval` vs `Evaluates`, `=` vs `≈`, or forward vs backward simulation).
5. *Broken-compiler counterexamples*: concrete defective passes (`fakeTranspose`, `evalRight`, `dupLeft`, `badDrop`, `topOnce`, `rightFirst`, `FlipStep`) proved wrong in Lean so you see what breaks when a premise is dropped.
6. *Board synthesis & 67 machine-checked Lean workbooks*: a collapsible *Board exercise* to sketch the chapter's core argument on paper, followed by graded ★/★★/★★★ exercises and homework (including a cross-chapter scalar-multiplication thread `C01-SCALE` through `C10-SCALE`) with inline browser workbooks and complete checked solutions.

# Setting up Lean
%%%
tag := "preface-setup"
%%%

There are three ways to run and check the 67 exercises of this book:

1. *Directly in your browser*: every exercise card in Chapters 0–10 has an inline *Practice in browser* workbook editor that preloads the chapter's definitions, saves your draft locally, and opens Lean 4 Web in one click.
2. *On your own computer*: install Lean 4 via the [official installation guide](https://lean-lang.org/install/) together with Python 3, download `practice.zip` from the home page or chapter links, extract it, and build the `pilot` workspace once:
3. *In GitHub Codespaces*: open the repository workspace from the [Lean sources](lean/index.html) page with the exact Lean 4 toolchain preinstalled.

```
cd pilot
lake build
lake env lean Chapter00/Core.lean
```

Inside `pilot`, each exercise provides a starter file (`exercises/NN/CNN-NAME.lean`) containing `sorry` placeholders and a grading command (`python3 check_exercise.py CNN-NAME MyFile.lean`) that checks declaration types, forbidden axioms, and computational tests.

Lean code uses several mathematical Unicode symbols. In VS Code and the browser Lean editor, type a backslash shortcut to insert each symbol:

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
  * `\ex`, `\iff`, `\forall`
  * `∃`, `↔`, `∀`
*
  * `\<`, `\>`
  * `⟨`, `⟩`
*
  * `\approx`, `\vdash`
  * `≈`, `⊢`
*
  * `\1`, `\2`
  * `₁`, `₂`
:::

# Further reading
%%%
tag := "preface-further"
%%%

Each chapter closes with targeted references; the four works below anchor the whole book:

* Xavier Leroy, [_The Formal Verification of Compilers_](https://xavierleroy.org/courses/DSSS-2017/slides.pdf), DeepSpec Summer School lecture slides, 2017. The direct blueprint for Part 2's stack-machine compilation and Chapter 10's forward-to-backward simulation architecture.
* Xavier Leroy, “Formal verification of a realistic compiler”, _Communications of the ACM_ 52(7), 2009, pp. 107–115. Architectural overview of the verified CompCert C compiler.
* Anne Baanen, Alexander Bentkamp, Jasmin Blanchette, Xavier Généreux, Johannes Hölzl, and Jannis Limperg, [_The Hitchhiker's Guide to Logical Verification_](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf), 2026 Desktop Edition. Inductive relations and operational semantics in Lean 4.
* Jeremy Avigad, Leonardo de Moura, Soonho Kong, and Sebastian Ullrich, [_Theorem Proving in Lean 4_](https://lean-lang.org/theorem_proving_in_lean4/). Reference manual for Lean 4's dependent type theory and tactic language.
