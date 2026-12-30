import VersoManual
import ToyJaxBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "Part 2 — A Stack Machine and Verified Code Generation" =>
%%%
tag := "part-2"
file := "part-2"
number := false
%%%

Part 2 (Chapters 6–7) lowers tree-shaped tensor expressions into flat lists of stack-machine instructions and proves that compiled code — before and after Part 1's optimizer — computes the exact same matrix or first error without disturbing any caller values already on the stack.

# From expression trees to linear instruction streams
%%%
tag := "part-2-question"
number := false
%%%

An expression evaluator enjoys Lean's call stack for free: when evaluating $`l + r`, the result of $`l` sits safely in a host variable while $`r` runs. A target machine has no expression tree. It executes a flat list of instructions (`load`, `push`, `transpose`, `add`) against a single mutable operand stack, introducing a brand-new failure mode — *stack underflow* — whenever an instruction finds fewer matrices than it needs.

To prove code generation $`G(e) = \mathrm{compile}\ e` correct, a theorem restricted to the empty initial stack $`[]` gets stuck immediately on addition: after $`G(l)` pushes $`a`, the code $`G(r)` starts on $`[a]`, not on $`[]`. Strengthening the contract to preserve *every* caller stack suffix $`s` unlocks both structural induction and compositional code splicing.

:::annotatedFormula
$`\forall s,\quad \mathrm{run}\ \rho\ (G(e))\ s \;=\; \begin{cases}\mathrm{ok}(m :: s) & (\mathrm{eval}\ \rho\ e = \mathrm{ok}(m)),\\ \mathrm{error}(\mathrm{eval}(d)) & (\mathrm{eval}\ \rho\ e = \mathrm{error}(d)).\end{cases}`

*Arbitrary stack-suffix invariance (`compile_stack`, Theorem 7.2)*: compiled code pushes $`m` cleanly above any saved stack $`s` on success, never reads or overwrites $`s`, and never fails with `stackUnderflow` (Corollary 7.3).

*Continuation compositionality (`optimized_after`, Theorem 7.4)*: combining `run_append` (Theorem 6.3) with `opt_equiv` (Theorem 5.3) guarantees $`\mathrm{run}\ \rho\ (G(\mathrm{opt}\ e) \mathbin{+\!+} k)\ s = \mathrm{run}\ \rho\ (G(e) \mathbin{+\!+} k)\ s` inside any larger program $`k`.
:::

# Chapter dependencies and pass contracts in Part 2
%%%
tag := "part-2-roadmap"
number := false
%%%

:::table +header
*
  * Chapter
  * Core artifacts (`Lean 4`)
  * Main theorem / contract
  * Buggy candidate ruled out
*
  * [Chapter 6](chapter-06/index.html)
  * `Instr`, `Stack`, `VMError`, `step`, `run`
  * Theorem 6.3 (`run_append`): $`\mathrm{run}\ \rho\ (p \mathbin{+\!+} q)\ s = \mathrm{run}\ \rho\ p\ s \gg\!= \mathrm{run}\ \rho\ q`
  * Swapping `b :: a :: rest` operand order in `step` (`add` pops right operand `b` from top, left `a` beneath)
*
  * [Chapter 7](chapter-07/index.html)
  * `compile`, `compile_stack`, `compiler_correct`, `optimized_after`
  * Theorems 7.2 & 7.4, Corollary 7.3 (`compile_no_underflow`)
  * `rightFirst` (`rightFirst_wrong`, Proposition 7.5: reversed operand emission reports wrong first error on `competing`)
:::

# Proof techniques introduced in Part 2
%%%
tag := "part-2-techniques"
number := false
%%%

:::table +header
*
  * Proof technique
  * Where it enters
  * Why it is essential
*
  * *Generalizing the accumulator (`induction p generalizing s`)*
  * Chapter 6 (§6.5, Theorem 6.3)
  * Executing the head instruction `i` changes `s` to a new stack `next`; the tail `code` needs the IH at `next`, not at the original `s`.
*
  * *Strengthening the induction hypothesis (`∀ s` suffix contract)*
  * Chapter 7 (§7.3, Theorem 7.2)
  * Turns the standalone corollary `compiler_correct` (`s = []`) into an inductive invariant where `G(r)` runs on `a :: s`.
*
  * *Monadic bind decomposition (`>>=` / `run_append`)*
  * Chapters 6–7 (§6.5, §7.3–7.5)
  * Splits `G(l) ++ G(r) ++ [.add]` and `G(opt e) ++ k` at module boundaries without unfolding the instruction list of `l`, `r`, or `k`.
:::
