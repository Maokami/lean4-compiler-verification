import VersoManual
import ToyJaxBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "Part 3 — Shape Safety, Small-Step Machine, and Simulation" =>
%%%
tag := "part-3"
file := "part-3"
number := false
%%%

Part 3 (Chapters 8–10) completes the compiler architecture on both ends: a static shape checker rules out runtime errors before any matrix entry is read, a relational small-step semantics exposes every intermediate machine configuration, and forward and backward simulation join Chapters 1–9 into one end-to-end verified pipeline theorem.

# Closing the verification loop from static shapes to small steps
%%%
tag := "part-3-question"
number := false
%%%

Parts 1 and 2 proved that optimization and compilation preserve *whatever* outcome an expression produces — including shape-mismatch errors. Real tensor compilers such as JAX (`jax.eval_shape`) go one step further at compile time and one step deeper at the target machine:

1. *Static shape safety (Chapter 8)*: From a shape environment $`\Gamma` giving only `(rows, cols)` pairs, `shapeOf` and the four `HasShape` rules ($`\Gamma \vdash e : sh`) decide compatibility without inspecting matrix entries. Whenever $`\rho` fits $`\Gamma`, evaluation is guaranteed to succeed with a matrix of shape $`sh`, and optimization preserves $`\Gamma \vdash \mathrm{opt}(e) : sh`.
2. *Deterministic small-step machine (Chapter 9)*: Replacing the recursive list runner `run` with one-instruction transitions $`\sigma \to_\rho \sigma'` (`MStep`) and finite step chains $`\sigma \to_\rho^* \tau` (`MStar`) exposes intermediate machine states, scales to nonterminating instructions (`RepeatStep`), and yields unique final endpoints (`MStar.final_unique`).
3. *Forward & backward simulation and the theorem chain (Chapter 10)*: Forward simulation carries every big-step source derivation to a matching `MStar` chain; machine determinism inverts forward simulation into backward simulation so *every* completed machine run is justified by the source semantics; and `pipeline` (Theorem 10.5) composes all four verified passes in seven lines.

:::annotatedFormula
$`\mathrm{Fits}\ \Gamma\ \rho \;\land\; (\Gamma \vdash e : sh) \;\Longrightarrow\; \exists m,\; \mathrm{eval}\ \rho\ e = \mathrm{ok}(m) \;\land\; \mathrm{shape}(m) = sh \;\land\; \langle G(\mathrm{opt}(e)) \mathbin{+\!+} k,\, s\rangle \to_\rho^* \langle k,\, m :: s\rangle`

*Static precondition (`Fits Γ ρ` & `HasShape Γ e sh`)*: checked once on shapes before execution; rules out every `EvalError` and `VMError`.

*End-to-end small-step guarantee (`pipeline`, Theorem 10.5)*: the optimized, compiled binary steps deterministically to the caller's continuation $`k` with the exact source matrix $`m` of shape $`sh` sitting above the untouched caller stack $`s`.
:::

# Chapter dependencies and pass contracts in Part 3
%%%
tag := "part-3-roadmap"
number := false
%%%

:::table +header
*
  * Chapter
  * Core artifacts (`Lean 4`)
  * Main theorem / contract
  * Buggy candidate / boundary exposed
*
  * [Chapter 8](chapter-08/index.html)
  * `ShapeEnv`, `shapeOf`, `HasShape`, `Fits`
  * Theorems 8.4 (`hasShape_iff`), 8.6 (`safety`), 8.7 (`complete`), 8.9 (`opt_hasShape`), Corollary 8.10 (`compiled_safe`)
  * Running in non-fitting $`\rho_D` (`¬ Fits ΓA ρD`), right-first static error prediction mismatch (`C08-ERROR`)
*
  * [Chapter 9](chapter-09/index.html)
  * `State`, `MStep`, `MStar`, `Final`
  * Theorems 9.6 (`MStep.deterministic`), 9.7–9.8 (`mstep_iff_step`, `run_ok_iff`, `run_error_iff`), Corollary 9.9 (`MStar.final_unique`)
  * Overlapping underflow guard ($`|s| \le 2`), nonterminating `RepeatStep` breaking total `run`
*
  * [Chapter 10](chapter-10/index.html)
  * `Matches`, `forward`, `backward`, `compiled_progress`, `pipeline`
  * Theorems 10.2 (`forward`), 10.3 (`backward`), 10.5 (`pipeline`), Corollary 10.4 (`compiled_progress`)
  * Nondeterministic `FlipStep.keep` & `NdStep.wrongLoad` (forward simulation holds, backward simulation fails!)
:::

# Proof techniques introduced in Part 3
%%%
tag := "part-3-techniques"
number := false
%%%

:::table +header
*
  * Proof technique
  * Where it enters
  * Why it scales to industrial compilers
*
  * *Existential witness carrying its own invariant (`∃ m, eval = ok m ∧ shape m = s`)*
  * Chapter 8 (§8.4, Theorem 8.6)
  * Without `shape m = s` inside the existential conclusion, the `add` case cannot prove that the left and right values have matching shapes.
*
  * *Reflexive-transitive closure & confluence at final endpoints* (`Final`)
  * Chapter 9 (§9.3–9.4, Corollary 9.9)
  * Decouples step-by-step execution from termination proofs and equates any two completed runs from the same start state.
*
  * *Forward simulation with generalized continuation & stack, inverted by determinism*
  * Chapter 10 (§10.2–10.3, Theorems 10.2–10.3)
  * CompCert's core architecture: prove forward simulation modularly per pass, compose them, and flip once into backward simulation via target determinism.
:::
