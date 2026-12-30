import VersoManual
import ToyJaxBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "Part 1 — Meaning of Tensor Expressions and a Verified Optimizer" =>
%%%
tag := "part-1"
file := "part-1"
number := false
%%%

Part 1 (Chapters 1–5) builds the source tensor expression language, defines what an expression means both when every shape matches and when an addition fails, proves that an evaluation function and an inductive big-step judgment agree, and constructs a verified bottom-up rewriting optimizer that eliminates every adjacent pair of transposes.

# Why Part 1 starts with meaning and errors
%%%
tag := "part-1-question"
number := false
%%%

An optimizing array compiler rewrites program syntax before seeing any runtime matrix. To ask whether a rewrite such as $`T(T(e)) \longrightarrow e` is *sound*, we first have to fix what an observable outcome is:

* In a total model without shape errors (Chapter 1), every expression denotes a matrix $`\mathrm{value}\ \rho\ e`, and cancelling two transposes reduces to coordinate involution $`\tau(\tau(m)) = m`.
* Once matrix addition checks operand shapes (Chapter 2), an expression can either return $`\mathrm{ok}(m)` or fail with $`\mathrm{error}(\mathrm{mismatch}(p,q))`. When two subexpressions fail with *different* errors — as in `competing` $`= (x + y) + (T(x) + y)` — evaluation order becomes observable.
* Fixing left-first error propagation in both the evaluator `eval` (Chapter 2) and the eight big-step rules `Evaluates` (Chapter 3) pins down observational equivalence $`u \approx v` (Chapter 4): two expressions are interchangeable only if they yield the exact same matrix *or* the exact same first error in every environment.

:::annotatedFormula
$`\forall e,\quad \mathrm{opt}(e) \approx e \;\land\; \mathrm{NoPair}(\mathrm{opt}(e))`

*Semantic preservation (`opt_equiv`, Theorem 5.3)*: for every environment $`\rho`, $`\mathrm{eval}\ \rho\ (\mathrm{opt}\ e) = \mathrm{eval}\ \rho\ e` — preserving both successful matrix values and left-first shape errors.

*Structural normal form (`opt_normal`, Theorem 5.5)*: no subexpression of $`\mathrm{opt}(e)` has the form $`T(T(d))`, ruling out trivial identity passes (`unchanged`) that preserve meaning without optimizing anything.
:::

# Chapter dependencies and pass contracts in Part 1
%%%
tag := "part-1-roadmap"
number := false
%%%

:::table +header
*
  * Chapter
  * Core artifacts (`Lean 4`)
  * Main theorem / contract
  * Buggy candidate ruled out
*
  * [Chapter 1](chapter-01/index.html)
  * `Matrix`, `shape`, `transpose`, `Expr`, `value`
  * Theorem 1.5 (`transpose_twice`): $`\tau(\tau(m)) = m`
  * `fakeTranspose` (right shape, zeroed entries)
*
  * [Chapter 2](chapter-02/index.html)
  * `EvalError`, `Result`, `addMatrices`, `eval`
  * Lemma 2.3 (`addMatrices_ok` / `addMatrices_mismatch`)
  * `evalRight` (disagrees on `competing`)
*
  * [Chapter 3](chapter-03/index.html)
  * `Evaluates` ($`\rho \vdash e \Downarrow R`), inversion lemmas
  * Theorems 3.2–3.3 (`evaluates_iff`), Corollary 3.4 (`evaluates_deterministic`)
  * Overlapping or missing error-propagation rules
*
  * [Chapter 4](chapter-04/index.html)
  * `Equiv` ($`u \approx v`), `Ctx`, `plug`, `Rewrites`, `Steps`
  * Theorems 4.5–4.6 (`Rewrites.sound`, `Steps.sound`)
  * `dupLeft` (changes entries and hides shape mismatches)
*
  * [Chapter 5](chapter-05/index.html)
  * `walk`, `cancelPair`, `opt`, `NoPair`
  * Theorems 5.2–5.3 (`walk_equiv`, `opt_equiv`), Theorem 5.5 (`opt_normal`)
  * `badDrop` (unsound), `unchanged` & `topOnce` (leave pairs)
:::

# Proof techniques introduced in Part 1
%%%
tag := "part-1-techniques"
number := false
%%%

:::table +header
*
  * Proof technique
  * Where it enters
  * When to choose it
*
  * *Extensional structure & function equality (`funext`)*
  * Chapter 1 (§1.6, Theorem 1.5)
  * Proving two matrices equal by showing equal `rows`, equal `cols`, and equal `entry i j` for all indices `i, j`.
*
  * *Case analysis on `Except` & decidable shape guards (`by_cases`)*
  * Chapter 2 (§2.4–2.5)
  * Splitting `eval ρ l` into `.error d` (short-circuit) vs `.ok a` and branching on `a.rows = b.rows ∧ a.cols = b.cols`.
*
  * *Rule induction vs structural induction (`induction h` vs `induction e`)*
  * Chapter 3 (§3.4–3.5)
  * Use rule induction when a derivation `h : Evaluates ρ e R` is given; use structural induction on `e` to build a derivation for `eval ρ e`.
*
  * *Derivation inversion (`cases h`)*
  * Chapter 3 (§3.6) & Chapter 4 (§4.6)
  * Reading the only possible premises back from the syntactic shape of a derived judgment.
*
  * *Algebraic pass parameterization (`walk f` + local law)*
  * Chapter 5 (§5.2–5.4)
  * Separating tree traversal from the local rewrite `cancelPair c ≈ .trans c` so future local rewrites (`foldLiteral`) reuse the same induction.
:::
