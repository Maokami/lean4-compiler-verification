import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Ch06

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Correctness of Code Generation" =>
%%%
tag := "ch07"
file := "chapter-07"
%%%

:::chapterGuide
*In this chapter.* Define a translation from expressions to machine instructions. Prove that its code, on any initial stack, pushes the value of the expression or stops with the first error, and combine this with the optimizer and with the code that follows.

*Prerequisites.* Chapters 2, 5 and 6.

*Next.* Chapter 8 checks the shapes of an expression before it runs and shows that the generated code of a checked expression cannot fail.
:::

*Lean 4* · [The Lean file of this chapter](lean/Ch07.html) · [All Lean sources](lean/index.html) · Module `Chapter07` · 7 exercises & homework (`C07-PREDICT`–`C07-LENGTH`)

:::keyTerms
Term :: Symbol / Lean :: Meaning :: First use
Code generation :: $`G(e)`, `compile` :: Postfix translation mapping `Expr` trees to flat `List Instr` sequences :: §7.1
Initial-stack invariant :: `compile_stack` :: For *every* starting stack `s`, `G(e)` leaves `ok (m :: s)` or `error (eval d)` :: §7.2–7.3
No underflow :: `compile_no_underflow` :: Generated code never terminates in `VMError.stackUnderflow n` :: §7.3
Continuation :: $`k : \mathrm{List}\ \mathrm{Instr}` :: Caller instructions following `G(opt e)` in `optimized_after` :: §7.4
:::

A compiler hands its code to a larger program. Values that the caller saved already lie on the stack, and the caller's own instructions run when the code ends. Chapter 6 wrote the code of $`x+⟨B⟩` by hand and ran it in such a setting; a compiler must write such code for every expression.

*Does the generated code keep the promise of the source, whatever code follows it?*

If the evaluator of Chapter 2 is an idealized interpreter and the machine of Chapter 6 an idealized processor, the translation of this chapter is an idealized compiler. It computes no value but writes instructions, so its correctness is a theorem about running them. We define *code generation* (Definition 7.1) and prove that the generated code, on any initial stack, pushes the value of the expression or stops with its first error (Theorem 7.2). Joined with Theorems 5.3 and 6.3, this lets any code follow (Theorem 7.4).

:::figureDiagram "ch07-compile-contract"
Why empty-stack induction gets stuck on `add`, how `compile_stack` preserves arbitrary caller stacks `s`, how `optimized_after` splices before continuation `k`, and why right-first code emission fails on `competing`.
:::

:::table +header
*
  * Aspect
  * Naive empty-stack statement (`s = []`)
  * Arbitrary initial-stack invariant (`∀ s`, `compile_stack`)
*
  * Statement on success
  * `run ρ (compile e) [] = .ok [m]`
  * `∀ s, run ρ (compile e) s = .ok (m :: s)`
*
  * Left child `G(l)` of `l + r`
  * Starts on `[]` and leaves `[a]`
  * Starts on `s` and leaves `a :: s`
*
  * Right child `G(r)` of `l + r`
  * *Stuck!* Needs behavior on `[a]`, which `s = []` IH does not provide
  * Instantiates `ihR` at `s' := a :: s` to reach `b :: a :: s` cleanly
*
  * Caller safety & splicing
  * Says nothing when caller values already sit on the stack
  * Guarantees caller stack `s` is untouched and composes with any continuation `++ k`
:::

The chapter uses the following results.

:::table +header
*
  * Number
  * Statement
  * Lean name
*
  * Definitions 2.1 and 2.4
  * `eval ρ e` is $`\mathrm{ok}(m)` or the first error $`\mathrm{error}(d)`. An addition evaluates its left operand first, and $`\mathrm{mismatch}(p,q)` names the left shape $`p` first.
  * `addMatrices`, `eval`
*
  * §2.6.2 and §2.6.3
  * The expression `competing` has two children that fail with different errors. `evalRight` evaluates the right operand of every addition first.
  * `competing`, `evalRight`
*
  * Theorem 5.3 and §5.5.3
  * $`\mathrm{eval}\ ρ\ (\mathrm{opt}(e))=\mathrm{eval}\ ρ\ e` for every $`ρ` and $`e`, and $`\mathrm{opt}(E)=x+⟨B⟩`. The size $`\mathrm{size}(e)` counts the nodes of $`e`.
  * `opt_equiv`, `size`
*
  * Definitions 6.1 and 6.2
  * $`\mathrm{add}` takes the top value $`b` as the right operand and the value $`a` below it as the left one, and wraps a shape error $`d` as $`\mathrm{eval}(d)`. An instruction without enough values gives $`\mathrm{stackUnderflow}(n)`. A run stops at the first error.
  * `step`, `run`
*
  * Theorem 6.3 and Corollary 6.4
  * $`\mathrm{run}\ ρ\ (p++q)\ s = (\mathrm{run}\ ρ\ p\ s >>= \mathrm{run}\ ρ\ q)`. If $`p` fails, $`p++q` fails with the same error.
  * `run_append`, `run_append_error`
*
  * §6.3
  * `observeStack` shows the result of a run as shapes and rows, or as the error.
  * `observeStack`
:::

```lean -show
namespace Chapter07

open Chapter01 (Matrix transpose)
open Chapter02 (Expr Env EvalError eval addMatrices competing SExpr seval)
open Chapter04 (A B D ρA ρD sumExpr bigE)
open Chapter05 (opt opt_equiv sopt size)
open Chapter06 (Instr Stack VMError step run run_append Observation observeStack
  ScaleInstr stepScale runScale)
```

# The translation rules and the two codes of $`E`
%%%
tag := "translation-rules"
%%%

When you translated $`x+⟨B⟩` in Chapter 6, you followed two rules. To add, push the value of the left operand, push the value of the right operand on top of it, and run $`\mathrm{add}`. It reads the top value as the right operand and the value below it as the left one. To transpose, push the value of the child and run $`\mathrm{transpose}`. Written out for each of the four forms of an expression, these rules are a function.

*Definition 7.1 (Code generation).* The code $`G(e)` of an expression $`e` is given by four equations.

$$`\begin{gathered}G(⟨m⟩)=[\mathrm{push}\ m] \qquad G(x)=[\mathrm{load}\ x] \\ G(T(e))=G(e)++[\mathrm{transpose}] \qquad G(l+r)=G(l)++G(r)++[\mathrm{add}]\end{gathered}`

The first two equations translate a leaf into one instruction, and the third reads “run the code of the child, then transpose the top value”. Read the fourth in three steps. (1) $`G(l)` pushes the value of $`l`. (2) $`G(r)` pushes the value of $`r` on top of it. (3) $`\mathrm{add}` takes the value of $`r` as the right operand and the value of $`l` as the left one, and pushes their sum. In (2), $`G(r)` starts on a stack that already holds the value of $`l`, and §7.2 turns on this fact. Lean groups the fourth right-hand side to the left, as $`(G(l)++G(r))++[\mathrm{add}]`, which matters once, in §7.3.

We would like to read $`G(e)` as “instructions that push exactly the value of $`e` on top of whatever stack is there”. That reading is not part of the definition. It is what Theorem 7.2 proves.

Applying the equations to $`E` from the outside in gives the following.

$$`\begin{aligned}G(T(T(x+⟨B⟩)))&=G(T(x+⟨B⟩))++[\mathrm{transpose}] \\ &=G(x+⟨B⟩)++[\mathrm{transpose}]++[\mathrm{transpose}] \\ &=G(x)++G(⟨B⟩)++[\mathrm{add}]++[\mathrm{transpose}]++[\mathrm{transpose}] \\ &=[\mathrm{load}\ x,\ \mathrm{push}\ B,\ \mathrm{add},\ \mathrm{transpose},\ \mathrm{transpose}]\end{aligned}`

The code of $`E` has five instructions. The optimized expression is $`\mathrm{opt}(E)=x+⟨B⟩`, so its code is the front of the third line, $`G(\mathrm{opt}(E))=[\mathrm{load}\ x,\ \mathrm{push}\ B,\ \mathrm{add}]`. These are the three instructions that you wrote by hand in Chapter 6. The two codes differ only in the two transposes at the end.

The examples use the matrices and environments of §6.1. $`ρ_A` maps $`x` to $`A`, $`ρ_D` maps $`x` to $`D`, and both map $`y` to $`D`.

:::table +header
*
  * Name
  * Shape
  * Rows
*
  * $`A`
  * 2×3
  * \[−2, −1, 0\], \[1, 2, 3\]
*
  * $`B`
  * 2×3
  * \[1, 1, 1\], \[1, 1, 1\]
*
  * $`D`
  * 3×1
  * \[2\], \[1\], \[0\]
*
  * $`S=A+B`
  * 2×3
  * \[−1, 0, 1\], \[2, 3, 4\]
*
  * $`τ(S)`
  * 3×2
  * \[−1, 2\], \[0, 3\], \[1, 4\]
:::

Suppose a caller has saved $`D` on the stack and wants the transpose of the value of $`E`. It runs $`G(\mathrm{opt}(E))++[\mathrm{transpose}]` on the initial stack $`[D]`. The table records the stack after each instruction in $`ρ_A`. The right column puts the five instructions of $`G(E)` in the same place.

:::table +header
*
  * Instruction run
  * $`G(\mathrm{opt}(E))++[\mathrm{transpose}]`
  * $`G(E)++[\mathrm{transpose}]`
*
  * (start)
  * $`[D]`
  * $`[D]`
*
  * $`\mathrm{load}\ x`
  * $`[A,D]`
  * $`[A,D]`
*
  * $`\mathrm{push}\ B`
  * $`[B,A,D]`
  * $`[B,A,D]`
*
  * $`\mathrm{add}`
  * $`[S,D]`　(end of generated code)
  * $`[S,D]`
*
  * $`\mathrm{transpose}`
  * $`[τ(S),D]`　(caller's instruction)
  * $`[τ(S),D]`
*
  * $`\mathrm{transpose}`
  * —
  * $`[S,D]`　(end of generated code)
*
  * $`\mathrm{transpose}`
  * —
  * $`[τ(S),D]`　(caller's instruction)
:::

After $`\mathrm{add}`, both columns hold $`[S,D]`. One value, $`S=A+B`, sits on the initial stack, and $`D` was never read. The caller's $`\mathrm{transpose}` then gives $`[τ(S),D]`, with $`τ(S)=[[−1,2],[0,3],[1,4]]`. The right column passes through $`[τ(S),D]` once more on the way, but both columns hand the caller the same stack and end with the same result.

In $`ρ_D`, on the same initial stack $`[D]`, the optimized code reaches $`[D,D]` after $`\mathrm{load}\ x` and $`[B,D,D]` after $`\mathrm{push}\ B`. Then $`\mathrm{add}` adds the left $`D` (3×1) and the right $`B` (2×3) and fails with $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`. By Corollary 6.4 the caller's $`\mathrm{transpose}` does not run. The wrapped error is the first error of $`E` in $`ρ_D`, with the shapes in the same order.

In Lean, `compile` has one clause for each equation of Definition 7.1. The pattern on the left is a constructor of expressions.

```lean (name := compile)
def compile : Expr → List Instr
  | .lit m => [.push m]
  | .var x => [.load x]
  | .trans e => compile e ++ [.transpose]
  | .add l r => compile l ++ compile r ++ [.add]
```

Translation is a function, and it never fails. Only running its code can fail, and Chapter 6 already fixed what a run means. Every theorem of this chapter is therefore an equation about running $`G(e)`, and each $`++` in the definition is a seam where a proof can cut the run with Theorem 6.3. Both codes of $`E` follow by unfolding, so `rfl` checks them. `#guard` checks two stacks of the table: $`[S,D]` when the generated code ends, and $`[τ(S),D]` after the caller's transpose.

```lean (name := two_codes)
example : compile bigE =
    [.load "x", .push B, .add, .transpose, .transpose] := rfl

example : compile (opt bigE) = [.load "x", .push B, .add] := rfl
```

```lean (name := handRun)
#guard observeStack (run ρA (compile (opt bigE)) [D]) ==
  .ok [((2, 3), [[-1, 0, 1], [2, 3, 4]]), ((3, 1), [[2], [1], [0]])]

#guard observeStack (run ρA (compile (opt bigE) ++ [.transpose]) [D]) ==
  .ok [((3, 2), [[-1, 2], [0, 3], [1, 4]]), ((3, 1), [[2], [1], [0]])]
```

# Why a theorem about the empty stack is not enough
%%%
tag := "empty-stack"
%%%

The simplest statement starts on the empty stack. If $`\mathrm{eval}\ ρ\ e=\mathrm{ok}(m)`, then $`\mathrm{run}\ ρ\ (G(e))\ []=\mathrm{ok}([m])`, and if $`\mathrm{eval}\ ρ\ e=\mathrm{error}(d)`, then the run gives $`\mathrm{error}(\mathrm{eval}(d))`. This statement is true, but induction on $`e` cannot prove it. An expression whose right operand is itself a sum shows why.

```lean (name := nested)
def nested : Expr := .add (.lit B) (.add (.var "x") (.lit B))

example : compile nested = [.push B, .load "x", .push B, .add, .add] := rfl
```

The code of $`\mathrm{nested}=⟨B⟩+(x+⟨B⟩)` is $`[\mathrm{push}\ B]`, then the three instructions of $`x+⟨B⟩`, then the outer $`\mathrm{add}`. In $`ρ_A` on the empty stack, the run passes through $`[B]`, $`[A,B]`, $`[B,A,B]` and $`[S,B]`, and the last $`\mathrm{add}` leaves $`B+S=[[0,1,2],[3,4,5]]`. When the code of the right operand starts, the stack is $`[B]`, not $`[]`.

In an induction on $`e`, the hypothesis for the right operand $`r` of a sum would also be about the empty stack: running $`G(r)` on $`[]` gives $`[b]`. The proof needs “running $`G(r)` on $`[a]` gives $`[b,a]`”, which that hypothesis does not cover. A transpose $`T(c)` has no such gap, because $`G(c)` starts on the same stack as $`G(T(c))`. Only the right operand of a sum starts on a different stack.

The remedy is a stronger statement in which the initial stack is any $`s`. The induction hypothesis then holds for every stack, and the right operand uses it at $`a::s`. A stronger statement makes the induction go through, for the same reason that Chapter 6 generalized the initial stack of Theorem 6.3. The empty-stack statement is the case $`s=[]`.

A caller needs this freedom twice. It chooses the initial stack $`s`, and it appends its own code $`k`. Theorem 7.2 handles $`s` for the generated code alone. Theorem 7.4 adds $`k` and the optimizer, and there Theorem 6.3 deals with $`k` without a new induction.

# Generated code and the initial stack
%%%
tag := "compile-stack"
%%%

In words, the conclusion is this. If the source succeeds with $`m`, the generated code pushes $`m` on the initial stack $`s` and leaves $`s` untouched. If the source fails with the first error $`d`, the code fails with the machine error $`\mathrm{eval}(d)`. Theorem 7.2 writes this sentence as one equation whose right-hand side depends on the result of the source.

:::annotatedFormula
$`\mathrm{run}\ \rho\ (G(l) \mathbin{+\!+} G(r) \mathbin{+\!+} [\mathrm{add}])\ s \;=\; \mathrm{run}\ \rho\ (G(l))\ s \;\gg\!=\; \mathrm{run}\ \rho\ (G(r) \mathbin{+\!+} [\mathrm{add}])`

*First seam (`List.append_assoc` + `run_append`)*: regroups `(G(l) ++ G(r)) ++ [.add]` into `G(l) ++ (G(r) ++ [.add])` so `ihL` applies at initial stack `s`.

*Second seam (at deeper stack `a :: s`)*: when `eval ρ l = .ok a`, cuts `G(r) ++ [.add]` again and applies `ihR` at `a :: s` — leaving `b :: a :: s` for `.add` to combine into `(a + b) :: s`.
:::

*Proof strategy.* Induct structurally on `e` while *generalizing the initial stack `s`* (`induction e generalizing s with`). In the `.trans` and `.add` branches, never unfold `compile c` for a subexpression: treat `compile l` and `compile r` as black-box instruction lists, cut each `++` seam with `run_append` (Theorem 6.3), rewrite with `ihL` (at `s`) and `ihR` (at `a :: s`), and case-split on `eval ρ l` and `eval ρ r` so both sides reduce to the exact same `addMatrices a b` call.

*Theorem 7.2 (Generated code and the initial stack).* For every environment $`ρ`, expression $`e` and stack $`s`, if $`\mathrm{eval}\ ρ\ e=\mathrm{ok}(m)` then $`\mathrm{run}\ ρ\ (G(e))\ s=\mathrm{ok}(m::s)`, and if $`\mathrm{eval}\ ρ\ e=\mathrm{error}(d)` then $`\mathrm{run}\ ρ\ (G(e))\ s=\mathrm{error}(\mathrm{eval}(d))`.

_Proof._ By structural induction on $`e`, with an induction hypothesis that holds for every stack. For a child $`c` it says: for every $`s'`, running $`G(c)` on $`s'` gives the result above.

_Cases $`⟨m⟩` and $`x`._ One instruction gives $`\mathrm{ok}(m::s)` or $`\mathrm{ok}(ρ(x)::s)`, and the source gives $`\mathrm{ok}(m)` or $`\mathrm{ok}(ρ(x))`.

_Case $`T(c)`._ $`G(T(c))=G(c)++[\mathrm{transpose}]`. Theorem 6.3 cuts the run at the seam into $`\mathrm{run}\ ρ\ (G(c))\ s>>=\mathrm{run}\ ρ\ [\mathrm{transpose}]`, and the induction hypothesis at $`s` gives the front part. If $`c` fails with $`\mathrm{error}(d)`, the front part is $`\mathrm{error}(\mathrm{eval}(d))`, `>>=` returns it, and $`T(c)` fails with the same $`d`. If $`c` succeeds with $`m`, the front part is $`\mathrm{ok}(m::s)`, and $`\mathrm{transpose}` gives $`\mathrm{ok}(τ(m)::s)`, the value of $`T(c)` on top of $`s`.

_Case $`l+r`._ Regroup the code as $`G(l)++(G(r)++[\mathrm{add}])`. Cut after $`G(l)` with Theorem 6.3, and use the induction hypothesis for $`l` at $`s`.

* _If $`l` fails with $`\mathrm{error}(d)`,_ the rest does not run, and the source also fails with $`d` without evaluating $`r`.
* _If $`l` succeeds with $`a`,_ the rest $`G(r)++[\mathrm{add}]` runs on $`a::s`. Cut again after $`G(r)` and use the induction hypothesis for $`r` at the stack $`a::s`. This is the use for which the hypothesis had to hold for every stack.
  * _If $`r` fails with $`\mathrm{error}(d)`,_ $`\mathrm{add}` does not run, and the source fails with the same $`d`.
  * _If $`r` succeeds with $`b`,_ the stack is $`b::a::s`, and $`\mathrm{add}` reads $`b` as the right operand and $`a` as the left one. It gives $`\mathrm{ok}(m::s)` when $`a+b=m`, and $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(\mathrm{shape}\ a,\ \mathrm{shape}\ b)))` when the shapes differ. The source adds the same $`a` and $`b` in the same order. □

Two orders had to agree in the last case. The code runs $`G(l)` first, as the source evaluates $`l` first. And $`\mathrm{add}` reads the value pushed first as its left operand, as the source names the shape of $`l` first. A translation that got either order wrong could still give the right values on success, but its errors would differ. §7.5 shows such a translation.

The Lean proof has the same cases. The right-hand side of the statement is a `match` on `eval ρ e`. Once `cases` replaces that computation by a constructor, the `match` computes to one branch. In the table, `R u t` abbreviates the `match` for an expression `u` and a stack `t`, that is, `match eval ρ u with | .ok m => .ok (m :: t) | .error d => .error (.eval d)`. The table shows the goal of the case `add l r ihL ihR` after each step.

:::table +header
*
  * Tactic
  * Goal afterwards
*
  * (start of the case)
  * `⊢ run ρ (compile (.add l r)) s = R (.add l r) s`
*
  * `rw [compile, List.append_assoc, run_append, ihL]`
  * `⊢ R l s >>= run ρ (compile r ++ [.add]) = R (.add l r) s`
*
  * `simp only [eval]`
  * On the right, `eval ρ (.add l r)` becomes a `do` block that evaluates `l`, then `r`, then `addMatrices`.
*
  * `cases eval ρ l with`, branch `error d`
  * Both sides compute to `.error (.eval d)`, and `rfl` closes the goal.
*
  * Branch `ok a`, `change run ρ (compile r ++ [.add]) (a :: s) = _`
  * `⊢ run ρ (compile r ++ [.add]) (a :: s) = …`, with `.ok a` for `eval ρ l` on the right.
*
  * `rw [run_append, ihR]`
  * `⊢ R r (a :: s) >>= run ρ [.add] = …`
*
  * `cases eval ρ r with`, branch `error d`
  * Both sides compute to `.error (.eval d)`, and `rfl` closes the goal.
*
  * Branch `ok b`, `change …`, `simp only [run, step]`
  * One step of `add` on `b :: a :: s` on the left, `match addMatrices a b with …` on the right. `cases addMatrices a b <;> rfl` closes both results.
:::

```lean (name := compile_stack)
theorem compile_stack (ρ : Env) (e : Expr) (s : Stack) :
    run ρ (compile e) s =
      match eval ρ e with
      | .ok m => .ok (m :: s)
      | .error d => .error (.eval d) := by
  induction e generalizing s with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    rw [compile, run_append, ih]
    simp only [eval]
    cases eval ρ c <;> rfl
  | add l r ihL ihR =>
    rw [compile, List.append_assoc, run_append, ihL]
    simp only [eval]
    cases eval ρ l with
    | error d => rfl
    | ok a =>
      change run ρ (compile r ++ [.add]) (a :: s) = _
      rw [run_append, ihR]
      cases eval ρ r with
      | error d => rfl
      | ok b =>
        change run ρ [.add] (b :: a :: s) =
          match addMatrices a b with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d)
        simp only [run, step]
        cases addMatrices a b <;> rfl
```

`t₁ <;> t₂` runs `t₂` on every goal that `t₁` leaves. In the case `trans`, `cases eval ρ c` leaves a success and a failure, and `rfl` closes both. In the case `add` the branches need different tactics, so each is written out with `cases … with`. The two `change` lines restate the goal in a form that is equal by definition. After the left part, the goal holds `Except.ok (a :: s) >>= run ρ (compile r ++ [.add])`, and only in the form `run ρ (compile r ++ [.add]) (a :: s)` can `rw [run_append]` find the next seam. The last `change` writes the right side as a `match` on `addMatrices a b`, so that one split serves both sides.

Theorem 7.2 has a consequence that both of its branches show at once: neither is a stack underflow.

*Corollary 7.3 (Generated code never underflows the stack).* For every $`ρ`, $`e`, $`s` and $`n`, $`\mathrm{run}\ ρ\ (G(e))\ s≠\mathrm{error}(\mathrm{stackUnderflow}(n))`.

_Proof._ By Theorem 7.2 the run gives $`\mathrm{ok}(m::s)` or $`\mathrm{error}(\mathrm{eval}(d))`, and neither is $`\mathrm{error}(\mathrm{stackUnderflow}(n))`. □

The corollary holds on the empty stack and for inputs of the wrong shapes. Each $`\mathrm{add}` of the code runs on the two values that $`G(l)` and $`G(r)` pushed, and each $`\mathrm{transpose}` on the value that $`G(c)` pushed. The generated code supplies every value it reads, so a stack underflow in a run comes from the caller's code (§7.6.2). In Lean, `rw [compile_stack]` turns the run into the `match`, and in each branch `cases h` finds that the hypothesis equates two different constructors.

```lean (name := compile_no_underflow)
theorem compile_no_underflow (ρ : Env) (e : Expr) (s : Stack) (n : Nat) :
    run ρ (compile e) s ≠ .error (.stackUnderflow n) := by
  rw [compile_stack]
  cases eval ρ e <;> intro h <;> cases h
```

Two steps of the proof of Theorem 7.2 are easy to miss. The first is `generalizing s`. Without it, the hypothesis `ihR` speaks about the stack `s` alone, while the right code runs on `a :: s`. In the fragment below, `rw [ihR]` cannot find its pattern, and `fail_if_success` records that failure. Only Theorem 7.2 itself, stated for every stack, closes the goal. The `set_option` line silences the warning that a hypothesis is used only inside `fail_if_success`.

```lean (name := pitfall_generalize)
set_option linter.unusedVariables false in
example (ρ : Env) (r : Expr) (s : Stack) (a : Matrix)
    (ihR : run ρ (compile r) s =
      match eval ρ r with
      | .ok m => .ok (m :: s)
      | .error d => .error (.eval d)) :
    run ρ (compile r) (a :: s) =
      match eval ρ r with
      | .ok m => .ok (m :: a :: s)
      | .error d => .error (.eval d) := by
  fail_if_success rw [ihR]
  exact compile_stack ρ r (a :: s)
```

The second is the seam. `compile (.add l r)` is `(compile l ++ compile r) ++ [.add]`, so `rw [run_append]` cuts it before the last `add`, and no `run ρ (compile l) …` appears for `ihL` to rewrite. The proof first moves the parentheses with `List.append_assoc`, the regrouping step of the paper proof.

```lean (name := pitfall_assoc)
set_option linter.unusedVariables false in
example (ρ : Env) (l r : Expr) (s : Stack)
    (ihL : ∀ s', run ρ (compile l) s' =
      match eval ρ l with
      | .ok m => .ok (m :: s')
      | .error d => .error (.eval d)) :
    run ρ (compile (.add l r)) s =
      match eval ρ (.add l r) with
      | .ok m => .ok (m :: s)
      | .error d => .error (.eval d) := by
  rw [compile, run_append]
  fail_if_success rw [ihL]
  rw [← run_append]
  exact compile_stack ρ (.add l r) s
```

# Optimization and continuation code
%%%
tag := "optimized-continuation"
%%%

The caller of §7.1 runs the code of the optimized expression on its own stack $`s` and then runs its own code $`k`. It needs to know on which stack $`k` starts, or whether $`k` starts at all. The answer must depend only on the source $`e` before optimization, because $`e` is what the programmer wrote.

*Theorem 7.4 (Optimized code and continuation).* For every environment $`ρ`, expression $`e`, stack $`s` and instruction sequence $`k`, if $`\mathrm{eval}\ ρ\ e=\mathrm{ok}(m)` then $`\mathrm{run}\ ρ\ (G(\mathrm{opt}(e))++k)\ s=\mathrm{run}\ ρ\ k\ (m::s)`, and if $`\mathrm{eval}\ ρ\ e=\mathrm{error}(d)` then $`\mathrm{run}\ ρ\ (G(\mathrm{opt}(e))++k)\ s=\mathrm{error}(\mathrm{eval}(d))`.

If the source succeeds with $`m`, $`k` starts on $`m::s`. If the source fails, $`k` never starts and the first error of the source is the result. In the first case $`k` decides the final result and may fail itself. The theorem states what $`k` receives, not what $`k` does with it.

_Proof._ A chain of three equations, with no new induction.

$$`\begin{aligned}&\mathrm{run}\ ρ\ (G(\mathrm{opt}(e))++k)\ s && \\ &=\mathrm{run}\ ρ\ (G(\mathrm{opt}(e)))\ s>>=\mathrm{run}\ ρ\ k && (6.3) \\ &=R_{\mathrm{opt}(e)}>>=\mathrm{run}\ ρ\ k && (7.2) \\ &=R_{e}>>=\mathrm{run}\ ρ\ k && (5.3)\end{aligned}`

Here $`R_u` is the right-hand side of Theorem 7.2 for $`u`: $`\mathrm{ok}(m::s)` if $`\mathrm{eval}\ ρ\ u=\mathrm{ok}(m)`, and $`\mathrm{error}(\mathrm{eval}(d))` if $`\mathrm{eval}\ ρ\ u=\mathrm{error}(d)`. The first line cuts at the seam between the generated code and $`k`. The second applies Theorem 7.2 to $`\mathrm{opt}(e)`, which it covers because it holds for every expression. The third replaces $`R_{\mathrm{opt}(e)}` by $`R_e`, since Theorem 5.3 gives $`\mathrm{eval}\ ρ\ (\mathrm{opt}(e))=\mathrm{eval}\ ρ\ e`. Computing `>>=` finishes: $`\mathrm{ok}(m::s)>>=\mathrm{run}\ ρ\ k` is $`\mathrm{run}\ ρ\ k\ (m::s)`, and $`\mathrm{error}(\mathrm{eval}(d))` is returned unchanged. □

Each line cites one result: Theorem 6.3 cuts code, Theorem 7.2 trades a run for an evaluation, and Theorem 5.3 removes the optimizer. Without the third line, the chain proves the same theorem for $`G(e)++k`, which is the homework [C07-PLAIN](chapter-07/index.html#C07-PLAIN).

In Lean, `calc` writes the chain as it stands on paper. Its first line gives the starting expression and the first equation. Each later line `_ = e := h` gives the next expression `e` and its justification `h`, and `_` stands for the right-hand side of the line above.

```lean (name := optimized_after)
theorem optimized_after (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile (opt e) ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error d => .error (.eval d) := by
  calc run ρ (compile (opt e) ++ k) s
      = (run ρ (compile (opt e)) s >>= run ρ k) := run_append ρ _ k s
    _ = ((match eval ρ (opt e) with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d)) >>= run ρ k) := by rw [compile_stack]
    _ = (match eval ρ e with
          | .ok m => run ρ k (m :: s)
          | .error d => .error (.eval d)) := by
        rw [opt_equiv e ρ]
        cases eval ρ e <;> rfl
```

The first justification, `run_append ρ _ k s`, applies Theorem 6.3. In the second line, `rw [compile_stack]` turns the run on the left into the `match` of Theorem 7.2, and the two sides become equal. The third line rewrites with `opt_equiv e ρ`, the equation of Theorem 5.3 for the environment `ρ`, and splits on the result of the source.

The second line hides a trap. Lean compiles every `match` inside a statement into an auxiliary function. Here `rw` alone closes the line, because Theorem 7.2 in the same file created a `match` of the same shape, and Lean reuses its function. In another file the two `match` expressions become different functions, such as `compile_stack.match_1` and the new theorem's `match_1`. The `rfl` that `rw` tries at the end then fails, although the two sides look the same on screen. One more `rfl` closes the goal, because the two functions unfold to the same definition. [The solution of C07-PLAIN](chapter-07/index.html#sol-C07-PLAIN) is an example.

The table runs the same generated code for three callers. The last column is the final result.

:::table +header
*
  * $`x`
  * Initial stack $`s`
  * Continuation code $`k`
  * What Theorem 7.4 says
  * Final result
*
  * $`A`
  * $`[D]`
  * $`[\mathrm{transpose}]`
  * Run $`k` on $`[S,D]`
  * $`\mathrm{ok}([τ(S),D])`
*
  * $`A`
  * $`[]`
  * $`[\mathrm{add}]`
  * Run $`k` on $`[S]`
  * $`\mathrm{error}(\mathrm{stackUnderflow}(2))`
*
  * $`D`
  * $`[]`
  * $`[\mathrm{add}]`
  * Source error; $`k` does not run
  * $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`
:::

The first call is the run of §7.1. In the second, the source succeeds but the run fails: the stack holds only $`S` when the continuation $`\mathrm{add}` needs two values. The fault lies with the caller, who prepared one operand. The third call has the same continuation and a different error. The source fails first, and the continuation $`\mathrm{add}` never starts. The `#guard` lines check the last column.

```lean (name := three_calls)
#guard observeStack (run ρA (compile (opt bigE) ++ [.transpose]) [D]) ==
  .ok [((3, 2), [[-1, 2], [0, 3], [1, 4]]), ((3, 1), [[2], [1], [0]])]
#guard observeStack (run ρA (compile (opt bigE) ++ [.add]) []) ==
  .error (.stackUnderflow 2)
#guard observeStack (run ρD (compile (opt bigE) ++ [.add]) []) ==
  .error (.eval (.shapeMismatch (3, 1) (2, 3)))
```

# Why translation must start from the left
%%%
tag := "left-first-translation"
%%%

Swap the code of the two children in the fourth equation of Definition 7.1. This gives $`G'(l+r)=G'(r)++G'(l)++[\mathrm{add}]`, with the other three equations unchanged. In Lean this translation is `rightFirst`.

```lean (name := rightFirst)
def rightFirst : Expr → List Instr
  | .lit m => [.push m]
  | .var x => [.load x]
  | .trans e => rightFirst e ++ [.transpose]
  | .add l r => rightFirst r ++ rightFirst l ++ [.add]
```

On inputs that succeed, the mistake does not show. Since $`G'(x+⟨B⟩)=[\mathrm{push}\ B,\ \mathrm{load}\ x,\ \mathrm{add}]`, in $`ρ_A` the $`\mathrm{add}` reads $`B` as the left operand and $`A` as the right one, and computes $`B+A`. Integer addition commutes, so $`B+A=A+B=S`. In general, two matrices of the same shape satisfy $`b+a=a+b`, and the condition that the shapes agree is symmetric. So `rightFirst` leaves the same stack as `compile` whenever the source succeeds. `addMatrices_swap` and `rightFirst_ok` prove this. The second is the induction of Theorem 7.2 with the two operands exchanged.

```lean
theorem addMatrices_swap {a b m : Matrix} (h : addMatrices a b = .ok m) :
    addMatrices b a = .ok m := by
  obtain ⟨ra, ca, fa⟩ := a
  obtain ⟨rb, cb, fb⟩ := b
  unfold addMatrices at h ⊢
  by_cases hr : ra = rb
  · subst hr
    by_cases hc : ca = cb
    · subst hc
      simp only [↓reduceDIte] at h ⊢
      rw [← h]
      congr 2
      funext i j
      exact Int.add_comm _ _
    · simp [hc] at h
  · simp [hr] at h
```

```lean
theorem rightFirst_ok (ρ : Env) (e : Expr) (m : Matrix) (s : Stack)
    (h : eval ρ e = .ok m) : run ρ (rightFirst e) s = .ok (m :: s) := by
  induction e generalizing m s with
  | lit m' => cases h; rfl
  | var x => cases h; rfl
  | trans c ih =>
    cases hc : eval ρ c with
    | error d =>
      rw [show eval ρ (.trans c) = (eval ρ c).map transpose from rfl, hc] at h
      cases h
    | ok n =>
      rw [show eval ρ (.trans c) = (eval ρ c).map transpose from rfl, hc] at h
      cases h
      rw [rightFirst, run_append, ih n s hc]
      rfl
  | add l r ihL ihR =>
    cases hl : eval ρ l with
    | error d =>
      simp only [eval, hl] at h
      cases h
    | ok a =>
      cases hr : eval ρ r with
      | error d =>
        simp only [eval, hl, hr] at h
        cases h
      | ok b =>
        simp only [eval, hl, hr] at h
        change addMatrices a b = .ok m at h
        rw [rightFirst, List.append_assoc, run_append, ihR b s hr]
        change run ρ (rightFirst l ++ [.add]) (b :: s) = _
        rw [run_append, ihL a (b :: s) hl]
        change run ρ [.add] (a :: b :: s) = _
        simp only [run, step, addMatrices_swap h]
        rfl
```

Testing with successful inputs therefore cannot find the defect, but failing inputs can. Take the expression `competing`, $`(x+y)+(T(x)+y)`, of [§2.6.2](chapter-02/index.html#subexpression-observations) in $`ρ_A`, where $`x=A` (2×3) and $`y=D` (3×1). Both children fail. The first block checks that the definition of Chapter 2 is this expression.

```lean
example : competing =
    .add (.add (.var "x") (.var "y")) (.add (.trans (.var "x")) (.var "y")) := rfl
```

```lean (name := competing)
example : rightFirst competing =
    [.load "y", .load "x", .transpose, .add, .load "y", .load "x", .add, .add] := rfl

#guard observeStack (run ρA (compile competing ++ [.add]) []) ==
  .error (.eval (.shapeMismatch (2, 3) (3, 1)))
#guard observeStack (run ρA (rightFirst competing ++ [.add]) []) ==
  .error (.eval (.shapeMismatch (3, 1) (3, 2)))
```

The source evaluates the left sum $`x+y` first and fails with $`\mathrm{mismatch}(2×3,\,3×1)`, the shape of $`A` first. It never evaluates the right sum. The code of `compile` builds $`[D,A]` and fails with the same error at its first $`\mathrm{add}`, as Theorem 7.2 says. The code of `rightFirst` runs the right sum first, and within it the operand $`y` first. $`\mathrm{load}\ y` gives $`[D]`, $`\mathrm{load}\ x` gives $`[A,D]`, and $`\mathrm{transpose}` gives $`[τ(A),D]`, where $`τ(A)=[[−2,1],[−1,2],[0,3]]` is 3×2. Then $`\mathrm{add}` reads $`D` as the left operand and $`τ(A)` as the right one, and fails with $`\mathrm{mismatch}(3×1,\,3×2)`. This error comes from the other sum, and it names the two shapes in the other order.

Which sum fails first and which shape is named first are two separate choices. Both children fail here, so the root addition runs in no computation, and four errors are possible.

:::table +header
*
  * Failing sum
  * Left operand's shape first (the source's order)
  * Right operand's shape first
*
  * Left sum $`x+y`
  * $`\mathrm{mismatch}(2×3,\,3×1)`　← source, `compile`
  * $`\mathrm{mismatch}(3×1,\,2×3)`
*
  * Right sum $`T(x)+y`
  * $`\mathrm{mismatch}(3×2,\,3×1)`
  * $`\mathrm{mismatch}(3×1,\,3×2)`　← `rightFirst`
:::

The rows differ in the evaluation order and the columns in the order of the operands, the two orders that Theorem 7.2 needed. `evalRight` of [§2.6.3](chapter-02/index.html#right-first-evaluation) changes only the evaluation order. It enters the right sum first, obtains $`D` and then $`τ(A)`, and fails with $`\mathrm{mismatch}(3×2,\,3×1)`, the left shape first: the bottom-left cell. `rightFirst` computes the values in the same order, but its $`\mathrm{add}` reads the lower value, the one computed first, as the left operand. So the source's left operand $`τ(A)` moves to the right, and the error lands in the bottom-right cell. With one addition, as in $`x+⟨B⟩`, only the operand order shows. In $`ρ_D`, `rightFirst` gives $`\mathrm{mismatch}(2×3,\,3×1)` where the source gives $`\mathrm{mismatch}(3×1,\,2×3)` ([C07-ORDER](chapter-07/index.html#C07-ORDER)).

For `rightFirst`, the addition case of the proof of Theorem 7.2 breaks twice. When both children fail, its code reports the error of $`r`, not that of $`l`. When both succeed with different shapes, its stack is $`a::b::s`, and $`\mathrm{add}` reports $`\mathrm{mismatch}(\mathrm{shape}\ b,\ \mathrm{shape}\ a)`. One input refutes the whole statement.

*Proposition 7.5 (Right-first translation is wrong).* The equation of Theorem 7.2 with $`G'` in place of $`G` does not hold for every $`ρ`, $`e` and $`s`.

_Proof._ For `competing`, $`ρ_A` and the empty stack, the left side is $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,3×2)))` and the right side is $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(2×3,\,3×1)))`. □

In Lean, `rightFirst_wrong` applies the assumed equation to this input. `congrArg f h` turns an equation `h : u = v` into `f u = f v`, here with `f` the function `observeStack`. `revert` moves the resulting hypothesis back into the goal, so that `decide` can compute the whole implication and find the two observations different.

```lean (name := rightFirst_wrong)
theorem rightFirst_wrong :
    ¬ ∀ (ρ : Env) (e : Expr) (s : Stack),
        run ρ (rightFirst e) s =
          match eval ρ e with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d) := by
  intro h
  have same := congrArg observeStack (h ρA competing [])
  revert same
  decide
```

A language could just as well evaluate from the right, with a translation to match. The lesson is that the translation must follow the order that the source semantics promises. Even for `evalRight`, `rightFirst` would get the order of the shapes wrong, and a fix would need an instruction that swaps the two top values. Our source evaluates from the left and names the left shape first, so the code of the left child comes first, and $`\mathrm{add}` reads the value pushed first as the left operand.

# Going further
%%%
tag := "ch07-going-further"
%%%

The main line ends with Theorem 7.4 and Proposition 7.5. This section proves the same result with one induction, tests it at its boundaries, reads it backwards, and counts the instructions of generated code.

## Correctness by direct induction
%%%
tag := "direct-induction"
%%%

Theorem 7.4 without $`\mathrm{opt}` can also be proved by one induction on the expression that generalizes the initial stack $`s` and the continuation $`k` together.

```lean
theorem compile_correct_direct (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile e ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error d => .error (.eval d) := by
  induction e generalizing s k with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    simp only [compile, List.append_assoc, List.cons_append, List.nil_append, ih, eval]
    cases eval ρ c <;> rfl
  | add l r ihL ihR =>
    simp only [compile, List.append_assoc, List.cons_append, List.nil_append, ihL, eval]
    cases eval ρ l with
    | error d => rfl
    | ok a =>
      change run ρ (compile r ++ .add :: k) (a :: s) = _
      rw [ihR]
      cases eval ρ r with
      | error d => rfl
      | ok b =>
        change (do
          let next ← step ρ .add (b :: a :: s)
          run ρ k next) =
            match addMatrices a b with
            | .ok m => run ρ k (m :: s)
            | .error d => .error (.eval d)
        simp only [step]
        cases addMatrices a b <;> rfl
```

Both proofs are valid. In the addition case of the direct proof, the continuation is unfolded to `.add :: k`, so one goal mixes what the generated code does with what the caller's code does. The split proof keeps them apart. Theorem 7.2 is about the generated code alone, so its statement is short, and it gives Corollary 7.3 at once. Theorem 6.3 appends the caller's code, Theorem 5.3 inserts the optimizer, and Theorem 7.4 only joins the three. Another code generator would need a new Theorem 7.2 and nothing else.

Inspecting `compile_correct_direct` in the `add l r` case also reveals why multi-stage compiler proofs often generalize *both* the *initial stack* `s` and the *continuation* `k` in one *induction hypothesis*. After regrouping `(compile l ++ compile r ++ [.add]) ++ k` into `compile l ++ (compile r ++ .add :: k)`, neither child runs with the outer pair `(s, k)`: the left child changes the suffix code, and the right child changes both the stack and the suffix code. Chapter 10 reuses this exact dual generalization when small-step execution relations replace the function equation `run_append`.

:::table +header
*
  * Subexpression in `add l r`
  * Starting stack passed to IH
  * Suffix continuation passed to IH
  * Why unstrengthened `(s, k)` fails
*
  * Outer expression `l + r`
  * `s`
  * `k`
  * (outer goal before splitting)
*
  * Left child `l` (`ihL`)
  * `s`
  * `compile r ++ .add :: k`
  * Fails unless `k` is generalized over arbitrary suffix lists
*
  * Right child `r` (`ihR`, after `eval ρ l = .ok a`)
  * `a :: s`
  * `.add :: k`
  * Fails unless both `s` and `k` are generalized together
:::

## Boundary cases
%%%
tag := "boundary-cases"
%%%

Predict whether each statement is true before you read on. In statements 1, 2 and 4 the initial stack is empty.

1. $`\mathrm{run}\ ρ_A\ (G(\mathrm{opt}(E))++[\mathrm{add}])\ []=\mathrm{error}(\mathrm{stackUnderflow}(2))`
1. $`\mathrm{run}\ ρ_D\ (G(\mathrm{opt}(E))++[\mathrm{add}])\ []=\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`
1. For every $`ρ`, $`s` and $`k`, $`\mathrm{run}\ ρ\ (G(E)++k)\ s=\mathrm{run}\ ρ\ (G(\mathrm{opt}(E))++k)\ s`
1. $`\mathrm{run}\ ρ_D\ ([\mathrm{transpose}]++(G(\mathrm{opt}(E))++[\mathrm{add}]))\ []=\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`

*1 is true.* The source succeeds with $`S`, so by Theorem 7.4 the continuation $`[\mathrm{add}]` starts on $`[S]` and underflows. By Corollary 7.3 the generated code never underflows, so the failing $`\mathrm{add}` is the caller's. The result alone does not say which $`\mathrm{add}` failed; the theorem does.

*2 is true.* In $`ρ_D` the source fails first, so the continuation never starts. Had it run, it would have underflowed as in statement 1. A run reports only its first error, and here the source's error hides the caller's.

*3 is true.* The two codes have five and three instructions, and their stacks differ during the run. $`G(E)` passes through $`[τ(S),D]` once more (§7.1). But Theorem 7.4 and its version without $`\mathrm{opt}` compute both sides from the same $`\mathrm{eval}\ ρ\ E`. “The same” means the same result for the caller, not the same intermediate stacks, just as $`≈` of Chapter 4 compares only final results.

*4 is false.* The preparation code $`[\mathrm{transpose}]` runs first and fails on the empty stack with $`\mathrm{stackUnderflow}(1)`, and by Corollary 6.4 nothing after it runs. Theorem 7.4 is about runs that start with the generated code. Preparation code $`p` must first be cut off with Theorem 6.3 and shown to succeed. With $`[\mathrm{push}\ B]` as preparation code, $`p` succeeds and the same run ends with the source's error. The homework [C07-REJECT](chapter-07/index.html#C07-REJECT) proves this in general.

```lean (name := prepare)
#guard observeStack (run ρD ([.transpose] ++ (compile (opt bigE) ++ [.add])) []) ==
  .error (.stackUnderflow 1)
#guard observeStack (run ρD ([.push B] ++ (compile (opt bigE) ++ [.add])) []) ==
  .error (.eval (.shapeMismatch (3, 1) (2, 3)))
```

Theorem 7.4 thus divides a run into the caller's preparation, the generated code and the caller's continuation, and it fixes the result of the middle part from the source alone. If the first part fails, the theorem does not apply. The last part may still fail, but the caller knows exactly which stack it receives.

## Reading the theorem backwards
%%%
tag := "reading-backwards"
%%%

Theorems 7.2 and 7.4 are equations, not implications, so Theorem 7.2 can also be read backwards. If the generated code ends with $`\mathrm{ok}(m::s)`, the source succeeded with $`m`, because the error branch is not an $`\mathrm{ok}`. This works because the source and the machine are both deterministic functions. For a language with nondeterminism or with runs that do not terminate, the two directions need separate proofs by simulation, which the further reading treats.

```lean
theorem compile_ok_source (ρ : Env) (e : Expr) (s : Stack) (m : Matrix)
    (h : run ρ (compile e) s = .ok (m :: s)) : eval ρ e = .ok m := by
  rw [compile_stack] at h
  cases he : eval ρ e with
  | error d => rw [he] at h; cases h
  | ok m' => rw [he] at h; cases h; rfl
```

The backward reading stops at the end of the generated code. Once a continuation runs, the final stack is its result and need not show the source's value. Below, the source $`⟨D⟩` gives $`D` (3×1), but after the continuation $`[\mathrm{transpose}]` the stack holds $`τ(D)` (1×3). Theorem 7.4 computes the final result from the result of the source, not the other way round.

```lean
example : run ρA (compile (.lit D) ++ [.transpose]) [] = .ok [transpose D] := rfl

example : eval ρA (.lit D) = .ok D := rfl

example : transpose D ≠ D := fun h => by
  have rows := congrArg Matrix.rows h
  revert rows
  decide
```

To see concretely why determinism is what turns forward *correctness* into backward *correctness*, consider a two-branch target execution relation `GlitchRun` that models a buggy processor with one extra transition. Its first *constructor*, `honest`, permits the normal deterministic outcome `run ρ code s`. Its second *constructor*, `skipTrans`, permits a bogus transition on any *instruction* list of the form `p ++ [.transpose]`: instead of executing the final `.transpose`, it silently drops it and finishes with `run ρ p s`.

Test both simulation directions on $`e=T(x)` in $`ρ_A` from the empty *stack*, where `compile (.trans (.var "x"))` is `[.load "x", .transpose]`. Under *forward* simulation (every source evaluation outcome is produced by *some* target execution), `GlitchRun` passes for every expression: `glitch_forward` simply picks the `honest` branch and reuses Theorem 7.2 (`compile_stack`). Under *backward* simulation (every completed target execution comes from a valid source outcome), `GlitchRun` fails as a *counterexample*: on $`T(x)`, the `skipTrans` branch outputs `.ok [A]` of *shape* $`2\times 3`, whereas `eval ρA (.trans (.var "x"))` produces only `.ok (transpose A)` of shape $`3\times 2`. Because `run` is a deterministic function with no second branch, `compile_ok_source` could invert `compile_stack` directly; Chapter 9 proves small-step determinism (`MStar.final_unique`) so Chapter 10 can bridge the exact same gap for relational machine semantics.

:::table +header
*
  * Simulation direction
  * Question asked on $`e = T(x)` in $`ρ_A`
  * Two-branch `GlitchRun`
  * Deterministic `run`
*
  * Forward (source $`\Longrightarrow` target)
  * Does `.ok (transpose A)` ($`3\times 2`) have a matching target run?
  * Holds via `honest` branch (`.ok [transpose A]`)
  * Holds (`compile_stack`)
*
  * Backward (target $`\Longrightarrow` source)
  * Does *every* target run match `eval ρA (T(x))`?
  * Fails via `skipTrans` branch (`.ok [A]`, $`2\times 3`)
  * Holds (`compile_ok_source`, unique output)
:::

```lean -keep
inductive GlitchRun (ρ : Env) : List Instr → Stack → Except VMError Stack → Prop where
  | honest (code : List Instr) (s : Stack) :
      GlitchRun ρ code s (run ρ code s)
  | skipTrans (p : List Instr) (s : Stack) :
      GlitchRun ρ (p ++ [.transpose]) s (run ρ p s)

theorem glitch_forward (ρ : Env) (e : Expr) (s : Stack) :
    GlitchRun ρ (compile e) s
      (match eval ρ e with
       | .ok m => .ok (m :: s)
       | .error d => .error (.eval d)) := by
  rw [← compile_stack ρ e s]
  exact .honest (compile e) s

theorem glitch_bogus_run :
    GlitchRun ρA (compile (.trans (.var "x"))) [] (.ok [A]) :=
  .skipTrans [.load "x"] []

theorem glitch_backward_fails :
    ∃ out, GlitchRun ρA (compile (.trans (.var "x"))) [] out ∧
      out ≠ (match eval ρA (.trans (.var "x")) with
             | .ok m => .ok [m]
             | .error d => .error (.eval d)) := by
  refine ⟨.ok [A], glitch_bogus_run, ?_⟩
  intro h
  have hobs := congrArg observeStack h
  revert hobs
  decide
```

## The length of generated code
%%%
tag := "code-length"
%%%

Each node of an expression becomes exactly one instruction. A leaf becomes $`\mathrm{push}` or $`\mathrm{load}`, $`T` becomes $`\mathrm{transpose}`, and $`+` becomes $`\mathrm{add}`. So the length of $`G(e)` is $`\mathrm{size}(e)`, the number of nodes that §5.5.3 used to bound rewriting. $`G(E)` has five instructions and $`G(\mathrm{opt}(E))` has three, the sizes of $`E` and of $`\mathrm{opt}(E)`.

```lean (name := codeLength)
#guard (compile bigE).length == 5 && size bigE == 5
#guard (compile (opt bigE)).length == 3 && size (opt bigE) == 3
#guard (rightFirst bigE).length == 5
```

The count says nothing about time. No definition here gives an instruction a cost, so the two instructions that optimization saves on $`E` are a fact about lengths only. The count cannot catch the mistake of §7.5 either, because `rightFirst` emits the same instructions in another order. The homework [C07-LENGTH](chapter-07/index.html#C07-LENGTH) proves both lengths for every expression with `omega`.

# Summary
%%%
tag := "ch07-summary"
number := false
%%%

The numbered definitions and results of this chapter:

:::table +header
*
  * Number
  * Statement
  * Lean name
*
  * Definition 7.1
  * $`G(⟨m⟩)=[\mathrm{push}\ m]`, $`G(x)=[\mathrm{load}\ x]`, $`G(T(e))=G(e)++[\mathrm{transpose}]`, $`G(l+r)=G(l)++G(r)++[\mathrm{add}]`.
  * `compile`
*
  * Theorem 7.2
  * On every initial stack $`s`, $`G(e)` gives $`\mathrm{ok}(m::s)` when $`e` gives $`\mathrm{ok}(m)`, and $`\mathrm{error}(\mathrm{eval}(d))` when $`e` gives $`\mathrm{error}(d)`.
  * `compile_stack`
*
  * Corollary 7.3
  * Generated code never ends in $`\mathrm{stackUnderflow}(n)`.
  * `compile_no_underflow`
*
  * Theorem 7.4
  * $`G(\mathrm{opt}(e))++k` passes $`m::s` to $`k` when $`e` gives $`\mathrm{ok}(m)`, and gives $`\mathrm{error}(\mathrm{eval}(d))` without running $`k` when $`e` gives $`\mathrm{error}(d)`.
  * `optimized_after`
*
  * Proposition 7.5
  * The right-first translation $`G'` does not satisfy the equation of Theorem 7.2.
  * `rightFirst`, `rightFirst_wrong`
:::

The central theorems rely only on `propext`, a standard axiom of Lean's core that `opt_equiv` of Chapter 5 also uses. This chapter adds no axiom.

```lean (name := axioms)
#print axioms compile_stack
#print axioms compile_no_underflow
#print axioms optimized_after
```

```leanOutput axioms
'Chapter07.compile_stack' depends on axioms: [propext]
```

```leanOutput axioms
'Chapter07.compile_no_underflow' depends on axioms: [propext]
```

```leanOutput axioms
'Chapter07.optimized_after' depends on axioms: [propext]
```

The Lean constructs of this chapter, in the order of the sections. The last column says whether a construct is new here or applies one from an earlier chapter in a new way.

:::table +header
*
  * Construct
  * What it does
  * Status
*
  * `match … with` in a theorem statement
  * Makes the conclusion depend on the constructor of a computed value. Each statement gets its own auxiliary function, so in another file `rfl` may be needed after `rw`.
  * New
*
  * `List.append_assoc`
  * `(p ++ q) ++ r = p ++ (q ++ r)`; moves a seam so that Theorem 6.3 cuts at it.
  * New
*
  * `t₁ <;> t₂`
  * Runs `t₂` on every goal that `t₁` leaves.
  * New
*
  * `calc`
  * Writes a chain of equations with a justification on each line; `_` is the right-hand side of the line above.
  * New
*
  * `subst h`, `congr 2`, `funext i j`
  * Eliminate a variable by an equation; reduce an equation between two constructor applications to their arguments; prove two functions equal pointwise.
  * New in the main text, in `addMatrices_swap` (§7.5); the solution of C02-SWAP named `funext`
*
  * `cases he : eval ρ e with`
  * Splits on a computed result and keeps the equation of each branch.
  * Chapter 3, applied in §7.5 and §7.6.3
*
  * `congrArg f h`, `revert h`
  * Apply `f` to both sides of an equation; move a hypothesis back into the goal so that `decide` computes the implication.
  * New
*
  * `List.length_append` with `omega`
  * Turns the length of a joined list into a sum, which `omega` combines with induction hypotheses.
  * `omega` from Chapter 0, applied in C07-LENGTH (§7.6.4)
:::

The practice problems of this chapter are in the [Exercises](chapter-07/index.html#ch07-exercises) and [Homework](chapter-07/index.html#ch07-homework) sections.

::::proofExercise "Board exercise — Why adding a stack-swap instruction still cannot fix right-first code generation"
In §7.5, `rightFirst (.add l r) = rightFirst r ++ rightFirst l ++ [.add]` got *two* things wrong: it evaluated `r` first and it also reversed the two operands on the stack right before `.add`. Suppose we extend the VM with an instruction `swapTop` (`b :: a :: rest ↦ a :: b :: rest`) and define `rightSwap (.add l r) = rightSwap r ++ rightSwap l ++ [.swapTop, .add]`. Does `rightSwap` agree with `compile` on $`E` in $`\rho_D`? Does it satisfy Theorem 7.2 on `competing` in $`\rho_A`?

1. On $`E = T(T(x + \langle B \rangle))` in $`\rho_D`, both leaves `x` and `⟨B⟩` succeed: `rightSwap` pushes `B`, then pushes `D` (`[D, B]`), `swapTop` flips them to `[B, D]`, and `.add` calls `addMatrices D B`, reporting `.shapeMismatch (3, 1) (2, 3)` — so `E` alone *no longer catches the bug*!
2. On `competing` $`= (x + y) + (T(x) + y)` in $`\rho_A`, however, `rightSwap` runs the code of the right child `T(x) + y` *first*, which immediately halts with `.shapeMismatch (3, 2) (3, 1)` before `x + y` or the outer `swapTop` is ever reached! Because `eval ρA competing` reports `.shapeMismatch (2, 3) (3, 1)`, `rightSwap` still violates Theorem 7.2.
::::

# Further reading
%%%
tag := "ch07-further"
number := false
%%%

* Xavier Leroy, [_The Formal Verification of Compilers_](https://xavierleroy.org/courses/DSSS-2017/slides.pdf), lecture slides, DeepSpec Summer School, 2017, slides 25–26, “Compilation of arithmetic expressions”, and slides 36–40, from “First verifications” to “Historical note”. The same translation of arithmetic expressions for a stack machine, the generalization its proof needs, and the first published compiler proof (McCarthy and Painter, 1967).
* Tobias Nipkow and Gerwin Klein, [_Concrete Semantics with Isabelle/HOL_](https://concrete-semantics.org/), Springer, 2014, §3.3 “Stack Machine and Compilation”. A compiler `comp` with the lemma that running `comp a` on any stack pushes the value of `a`, proved with the lemma about appended instruction lists.
* Xavier Leroy, “Formal verification of a realistic compiler”, _Communications of the ACM_ 52(7), 2009, pages 107–115. The CompCert C compiler, whose correctness is proved by forward and backward simulation.
* Anne Baanen, Alexander Bentkamp, Jasmin Blanchette, Xavier Généreux, Johannes Hölzl and Jannis Limperg, [_The Hitchhiker's Guide to Logical Verification_](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf), 2026 desktop edition, §5.7 “Lists” and §9.4 “Properties of the Big-Step Semantics”. An induction hypothesis made to hold for every second argument, and a mistyped rule that changes what a semantics allows.

# Exercises
%%%
tag := "ch07-exercises"
number := false
%%%

These are hand runs of generated code and short Lean proofs that use the translation of the main text. Draw the stacks on paper before you fill in observed values. Copying a starter file and running the checker work as described at the head of the [Chapter 1 exercises](chapter-01/index.html#ch01-exercises).

## C07-PREDICT · Three saved stacks ★
%%%
tag := "C07-PREDICT"
%%%

In an environment with $`x=A`, the caller appends $`\mathrm{add}` after the code of the optimized $`E`. When the generated code ends, $`S` lies on top of the stack, and below it is the stack that the caller saved. For the three saved stacks $`[A]`, $`[]` and $`[D]`, first predict the final observation on paper, then fill in `savedA`, `savedNone` and `savedD`. In every case the generated code succeeds (Theorem 7.2), so a failure comes from the continuation $`\mathrm{add}`.

Next, the right side of `predict_same` runs the same code with $`x=D` and an empty saved stack. Check that the two runs give the same observation. Write on paper whether each error is raised by the $`\mathrm{add}` of the generated code or by the $`\mathrm{add}` of the continuation code.

```
cp -n exercises/07/C07-PREDICT.lean MyC07Predict.lean
python3 check_exercise.py C07-PREDICT MyC07Predict.lean
```

Hint: in all three cases the continuation $`\mathrm{add}` reads the top $`S` as the right operand and the value below it as the left one. Once the values are filled in, `decide` checks each equation by calculation.

[Solution ↓](chapter-07/index.html#sol-C07-PREDICT)

## C07-RESUME · An implementation that loses the continuation code ★★
%%%
tag := "C07-RESUME"
%%%

`buggy` appends a transpose after the code of the optimized expression but throws away the `k` that the caller gave. First, for $`e=⟨D⟩`, $`s=[]` and $`k=[\mathrm{add}]`, fill in what `buggy` actually returns (`buggyResult`) and the result expected when $`k` runs too (`expectedResult`). Next, show as the negation of an equation that the two instruction sequences differ (`buggy_code_differs`). Finally, repair `program`, and prove the equation about its instruction sequence, `program_code`, and the equation about running it, `resume`.

```
cp -n exercises/07/C07-RESUME.lean MyC07Resume.lean
python3 check_exercise.py C07-RESUME MyC07Resume.lean
```

Hint: read the right-hand side of `program_code`, where all of $`k` comes after the transpose. For `resume`, unfold `program`, use Theorem 7.4 (`optimized_after`) with the continuation code `.transpose :: k`, and rewrite with `h`; one step of execution remains.

[Solution ↓](chapter-07/index.html#sol-C07-RESUME)

## C07-RIGHT · Where the right code starts ★
%%%
tag := "C07-RIGHT"
%%%

Run $`\mathrm{nested}=⟨B⟩+(x+⟨B⟩)` from §7.2 on the initial stack $`[D]` with $`x=A`. Fill in `beforeRight` with the stack just before the code of the right operand starts, and `finalNested` with the final stack. Then show with Theorem 7.2 that, on any initial stack, the generated code pushes exactly one value on that stack (`nested_pushes_one`).

```
cp -n exercises/07/C07-RIGHT.lean MyC07Right.lean
python3 check_exercise.py C07-RIGHT MyC07Right.lean
```

Hint: after `rw [compile_stack]`, `eval ρA nested` computes and the `match` reduces to its success branch. That value is the witness of the existential statement.

[Solution ↓](chapter-07/index.html#sol-C07-RIGHT)

## C07-ORDER · `rightFirst` seen through one addition ★
%%%
tag := "C07-ORDER"
%%%

$`x+⟨B⟩` has only one addition. Fill in `leftFirstError` and `rightFirstError` with the results of the two translations for $`x=D` on the empty stack. On paper, write which of the two changes of §7.5 causes the difference: the child translated first, or the order in which $`\mathrm{add}` reads its operands.

```
cp -n exercises/07/C07-ORDER.lean MyC07Order.lean
python3 check_exercise.py C07-ORDER MyC07Order.lean
```

Hint: in $`ρ_D` both $`x` and $`⟨B⟩` produce values, so the child translated first cannot change the first error. Draw the stack just before $`\mathrm{add}` in both codes.

[Solution ↓](chapter-07/index.html#sol-C07-ORDER)

# Homework
%%%
tag := "ch07-homework"
number := false
%%%

C07-PLAIN and C07-REJECT prove variants of Theorem 7.4 for the translation of the main text, and C07-LENGTH counts its instructions with `size` from Chapter 5. C07-SCALE extends the source and the translation with the scalar multiple and runs the code on the extended machine of the Chapter 6 homework. Copying a starter file and checking it work as in the exercises.

## C07-PLAIN · Theorem 7.4 without optimization ★★
%%%
tag := "C07-PLAIN"
%%%

Removing the third line of the `calc` of Theorem 7.4, the one that uses Theorem 5.3, gives the same theorem for unoptimized code. Prove `compile_after` with `calc`, using only Theorems 6.3 and 7.2.

```
cp -n exercises/07/C07-PLAIN.lean MyC07Plain.lean
python3 check_exercise.py C07-PLAIN MyC07Plain.lean
```

Hint: follow the `calc` of §7.4 without `opt`. If a goal remains after `rw [compile_stack]` although its two sides look identical, reread the paragraph on the auxiliary functions of `match` in §7.4.

[Solution ↓](chapter-07/index.html#sol-C07-PLAIN)

## C07-REJECT · A source error after preparation code ★★
%%%
tag := "C07-REJECT"
%%%

The caller places preparation code `setup`, the code of the optimized expression and continuation code `k`, in that order. Assume that `setup` succeeds and leaves the stack `prepared` (`ready`). Prove that if the source fails, the whole run gives that source error (`reject`). `rw [optimized_after]` on the first goal fails right away. Look at which code `run` runs first, and mark where Theorem 6.3 and where Theorem 7.4 are needed. Then show that without `ready` the same conclusion is false, with $`x=D`, the preparation code $`[\mathrm{transpose}]` and the empty initial stack (`ready_needed`).

```
cp -n exercises/07/C07-REJECT.lean MyC07Reject.lean
python3 check_exercise.py C07-REJECT MyC07Reject.lean
```

Hint: cut between `setup` and the rest with Theorem 6.3 (`run_append`) and rewrite with `ready`; the rest starts at `prepared`. For `ready_needed`, follow `rightFirst_wrong` of §7.5: apply the hypothesis to one input, compare with `congrArg observeStack`, then use `revert` and `decide`.

[Solution ↓](chapter-07/index.html#sol-C07-REJECT)

## C07-SCALE · Translating scalar multiplication ★★★
%%%
tag := "C07-SCALE"
%%%

This homework adds $`a·e`, with an integer factor $`a`, to the source and to the translation. The extended source `SExpr` and `seval` come from Chapter 2, the traversal `sopt` from Chapter 5, and `ScaleInstr`, `stepScale` and `runScale` from the Chapter 6 homework. Two facts are results of earlier homework: the extension of Theorem 6.3 ([C06-APPEND](chapter-06/index.html#C06-APPEND)), and the preservation of values by `sopt`, which follows from `swalk_value` of [C05-SCALE](chapter-05/index.html#C05-SCALE). The starter file states them as the propositions `ScaleAppend` and `SoptPreserves` and takes them as hypotheses. The solution also proves both, so the extended theorem finally holds without hypotheses.

First fill in the new clause of `scompile`, $`G(a·e)=G(e)++[\mathrm{scale}\ a]`; the other four clauses are those of Definition 7.1 with each instruction wrapped in `base`. Next prove the new branch of Theorem 7.2, `scompile_stack`, splitting into the cases where the child fails and succeeds. Then obtain `soptimized_after`, the extension of Theorem 7.4, without a new induction, and write down which theorem each line of the `calc` uses. Finally, for $`x=D`, fill in `zeroOnD` with the result of the code of $`0·(x+⟨B⟩)`, read with `observeStack`. Write in one sentence at which rule this result departs from a computation that returns a zero matrix unconditionally.

```
cp -n exercises/07/C07-SCALE.lean MyC07Scale.lean
python3 check_exercise.py C07-SCALE MyC07Scale.lean
```

Hint: the new branch has the shape of the transpose branch. Cut with `append`, use the child's induction hypothesis at the same stack `s`, and split on `seval ρ c`. The hypotheses `append` and `preserve` stand where a theorem name would, as in `rw [append]`, and `rw [scompile_stack append]` closes its line of the `calc` alone, because the `match` comes from the same file.

[Solution ↓](chapter-07/index.html#sol-C07-SCALE)

## C07-LENGTH · The length of generated code ★★
%%%
tag := "C07-LENGTH"
%%%

§7.6.4 counted the instructions of generated code. Prove the count for every expression, with `size` from §5.5.3.

1. The code of `compile` has as many instructions as the expression has nodes (`compile_length`).
1. So does the code of `rightFirst` (`rightFirst_length`).
1. On paper: the code of $`E` has five instructions and that of $`\mathrm{opt}(E)` three. Which nodes of $`E` account for the difference? Why do the two lengths say nothing about which translation is correct?

```
cp -n exercises/07/C07-LENGTH.lean MyC07Length.lean
python3 check_exercise.py C07-LENGTH MyC07Length.lean
```

Hint: use induction on the expression. The leaf cases are `rfl`. In the other cases, `simp only [compile, size, List.length_append, List.length_singleton]` turns the goal into an equation between sums, with `rightFirst` in place of `compile` for the second theorem, and `omega` closes it with the induction hypotheses.

[Solution ↓](chapter-07/index.html#sol-C07-LENGTH)

# Solutions
%%%
tag := "ch07-solutions"
number := false
%%%

The Lean block of each solution fills in the `sorry` of the starter file. Placed after the `import` and `open` lines at the head of the starter file, it passes the checker.

## C07-PREDICT
%%%
tag := "sol-C07-PREDICT"
%%%

With the saved stack $`[A]`, the continuation $`\mathrm{add}` adds the lower $`A` as the left operand and the upper $`S` as the right operand, leaving $`A+S`. Its first row is $`−2−1`, $`−1+0`, $`0+1`, so $`A+S=[[−3,−1,1],[3,5,7]]`. With the empty saved stack only $`S` is there, so $`\mathrm{add}` cannot pop two values. With the saved stack $`[D]`, the left $`D` (3×1) and the right $`S` (2×3) have different shapes. The two errors in `predict_same` give the same observation, but different instructions raise them.

The error on the left-hand side of that equation is raised by the continuation $`\mathrm{add}`; the $`\mathrm{add}` of the generated code added $`A` and $`B` and succeeded. On the right, the $`\mathrm{add}` of the generated code fails while adding $`D` and $`B`, and the continuation $`\mathrm{add}` does not run. The observed values alone cannot tell which instruction raised the error. Theorem 7.4 tells them apart by dividing the run into two parts.

```lean -keep
def trial (s : Stack) : Observation :=
  observeStack (run ρA (compile (opt bigE) ++ [.add]) s)

def savedA : Observation := .ok [((2, 3), [[-3, -1, 1], [3, 5, 7]])]

def savedNone : Observation := .error (.stackUnderflow 2)

def savedD : Observation := .error (.eval (.shapeMismatch (3, 1) (2, 3)))

theorem predict_savedA : trial [A] = savedA := by decide

theorem predict_savedNone : trial [] = savedNone := by decide

theorem predict_savedD : trial [D] = savedD := by decide

theorem predict_same :
    trial [D] = observeStack (run ρD (compile (opt bigE) ++ [.add]) []) := by decide
```

## C07-RESUME
%%%
tag := "sol-C07-RESUME"
%%%

`buggy` pushes $`D`, transposes it, and ends leaving the single value $`τ(D)` (1×3). If $`k` runs too, $`\mathrm{add}` runs on top of that single $`τ(D)` and fails with $`\mathrm{stackUnderflow}(2)`. The two instruction sequences are $`[\mathrm{push}\ D,\ \mathrm{transpose}]` and $`[\mathrm{push}\ D,\ \mathrm{transpose},\ \mathrm{add}]`, and they differ in the third position. `resume` uses Theorem 7.4 with the continuation code `.transpose :: k` and substitutes the hypothesis that the source succeeds with $`m`. What remains, `run ρ (.transpose :: k) (m :: s)`, is a single step of execution, so it computes by definition.

```lean -keep
def buggy (e : Expr) (_k : List Instr) : List Instr :=
  compile (opt e) ++ [.transpose]

def buggyResult : Observation := .ok [((1, 3), [[2, 1, 0]])]

def expectedResult : Observation := .error (.stackUnderflow 2)

theorem buggy_result :
    observeStack (run ρA (buggy (.lit D) [.add]) []) = buggyResult := by decide

theorem expected_result :
    observeStack (run ρA (compile (opt (.lit D)) ++ (.transpose :: [.add])) []) =
      expectedResult := by decide

theorem buggy_code_differs :
    buggy (.lit D) [.add] ≠ compile (opt (.lit D)) ++ (.transpose :: [.add]) := by
  intro h
  cases h

def program (e : Expr) (k : List Instr) : List Instr :=
  compile (opt e) ++ (.transpose :: k)

theorem program_code (e : Expr) (k : List Instr) :
    program e k = compile (opt e) ++ ([.transpose] ++ k) := by
  rfl

theorem resume (ρ : Env) (e : Expr) (m : Matrix) (h : eval ρ e = .ok m)
    (s : Stack) (k : List Instr) :
    run ρ (program e k) s = run ρ k (transpose m :: s) := by
  rw [program, optimized_after, h]
  rfl
```

## C07-RIGHT
%%%
tag := "sol-C07-RIGHT"
%%%

Just before the right code starts, $`\mathrm{push}\ B` has run once, so the stack is $`[B,D]`. In the final stack, the outer $`\mathrm{add}` places $`B+S=[[0,1,2],[3,4,5]]` on top of $`D`. In `nested_pushes_one`, `eval ρA nested` succeeds, so the first branch of Theorem 7.2 gives $`m::s`.

```lean -keep
def beforeRight : Observation :=
  .ok [((2, 3), [[1, 1, 1], [1, 1, 1]]), ((3, 1), [[2], [1], [0]])]

def finalNested : Observation :=
  .ok [((2, 3), [[0, 1, 2], [3, 4, 5]]), ((3, 1), [[2], [1], [0]])]

theorem right_start : observeStack (run ρA [.push B] [D]) = beforeRight := by decide

theorem nested_final : observeStack (run ρA (compile nested) [D]) = finalNested := by
  decide

theorem nested_pushes_one (s : Stack) :
    ∃ m, run ρA (compile nested) s = .ok (m :: s) := by
  rw [compile_stack]
  exact ⟨_, rfl⟩
```

## C07-ORDER
%%%
tag := "sol-C07-ORDER"
%%%

Both leaves succeed, so the choice of which child to translate first does not change the result for this expression. The difference comes from $`\mathrm{add}` reading the lower value as the left operand. `compile` pushes $`D` first and gives $`\mathrm{mismatch}(3×1,\,2×3)`, the same as the source; `rightFirst` pushes $`B` first, so $`B` becomes the left operand and it gives $`\mathrm{mismatch}(2×3,\,3×1)`.

```lean -keep
def leftFirstError : Observation := .error (.eval (.shapeMismatch (3, 1) (2, 3)))

def rightFirstError : Observation := .error (.eval (.shapeMismatch (2, 3) (3, 1)))

theorem compile_order :
    observeStack (run ρD (compile sumExpr) []) = leftFirstError := by decide

theorem rightFirst_order :
    observeStack (run ρD (rightFirst sumExpr) []) = rightFirstError := by decide
```

## C07-PLAIN
%%%
tag := "sol-C07-PLAIN"
%%%

The first line of the `calc` is Theorem 6.3 and the second is Theorem 7.2. The third splits on the result of the source and computes $`>>=`. The learner's file is a different file from the one with Theorem 7.2, so the two `match` expressions in the second line become different auxiliary functions, and `rfl` is needed once more after `rw [compile_stack]`. In the same file, as in this chapter of the book, `rw` alone closes the goal and no goal is left, so a separate `rfl` would be an error. The `<;> rfl` in the solution below applies `rfl` only to the goals that `rw` leaves, so it fits both cases.

```lean -keep
theorem compile_after (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile e ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error d => .error (.eval d) := by
  calc run ρ (compile e ++ k) s
      = (run ρ (compile e) s >>= run ρ k) := run_append ρ _ k s
    _ = ((match eval ρ e with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d)) >>= run ρ k) := by rw [compile_stack] <;> rfl
    _ = _ := by cases eval ρ e <;> rfl
```

## C07-REJECT
%%%
tag := "sol-C07-REJECT"
%%%

The code that runs first is `setup`. Theorem 6.3 cuts between `setup` and the rest, and `ready` substitutes the result of `setup`. The remaining run is `compile (opt e) ++ k` starting at `prepared`, and Theorem 7.4 together with `h` gives the source error. In `ready_needed`, $`E` fails in $`ρ_D` with $`\mathrm{mismatch}(3×1,\,2×3)`, but the preparation code $`\mathrm{transpose}` fails first on the empty stack.

```lean -keep
theorem reject (ρ : Env) (e : Expr) (d : EvalError) (h : eval ρ e = .error d)
    (s prepared : Stack) (setup k : List Instr)
    (ready : run ρ setup s = .ok prepared) :
    run ρ (setup ++ (compile (opt e) ++ k)) s = .error (.eval d) := by
  rw [run_append, ready]
  change run ρ (compile (opt e) ++ k) prepared = _
  rw [optimized_after, h]

theorem ready_needed :
    ¬ ∀ (ρ : Env) (e : Expr) (d : EvalError) (s : Stack) (setup k : List Instr),
        eval ρ e = .error d →
          run ρ (setup ++ (compile (opt e) ++ k)) s = .error (.eval d) := by
  intro h
  have claim := h ρD bigE (.shapeMismatch (3, 1) (2, 3)) [] [.transpose] [.add] rfl
  have seen := congrArg observeStack claim
  revert seen
  decide
```

## C07-SCALE
%%%
tag := "sol-C07-SCALE"
%%%

The new clause runs the child's code, which pushes a value, and then multiplies that single value by the factor. The new branch of Theorem 7.2 cuts between the child's code and $`[\mathrm{scale}\ a]` with `append`, and uses the child's induction hypothesis at the same stack $`s`. If the child fails, $`>>=` passes the error on unchanged. If it succeeds, $`\mathrm{scale}\ a` runs one step on $`m::s`. 

In the extension of Theorem 7.4, the first line uses the extension of Theorem 6.3 (`append`), the second the extension of Theorem 7.2 (`scompile_stack`), and the third the preservation of values by `sopt` (`preserve`). The code with factor 0 gives $`\mathrm{mismatch}(3×1,\,2×3)`, because the addition in the child fails first: $`\mathrm{scale}\ 0` runs only after the child's code has succeeded and pushed a value. A computation that returns a zero matrix unconditionally departs from Chapter 3's error rule for scalar multiplication (which passes on the child's error).

The last three theorems fill the two hypotheses. `scale_append_holds` repeats the induction of [C06-APPEND](chapter-06/index.html#C06-APPEND), and `sopt_preserves` first proves the local law of `scancel` and then preservation by structural induction, as `swalk_value` does in [C05-SCALE](chapter-05/index.html#C05-SCALE). With both, `soptimized_after_closed` holds without hypotheses.

```lean -keep
def ScaleAppend : Prop :=
  ∀ (ρ : Env) (first second : List ScaleInstr) (stack : Stack),
    runScale ρ (first ++ second) stack = (runScale ρ first stack >>= runScale ρ second)

def SoptPreserves : Prop :=
  ∀ (ρ : Env) (e : SExpr), seval ρ (sopt e) = seval ρ e

def scompile : SExpr → List ScaleInstr
  | .lit m => [.base (.push m)]
  | .var x => [.base (.load x)]
  | .trans e => scompile e ++ [.base .transpose]
  | .add l r => scompile l ++ scompile r ++ [.base .add]
  | .scale a e => scompile e ++ [.scale a]

theorem scompile_stack (append : ScaleAppend) (ρ : Env) (e : SExpr) (s : Stack) :
    runScale ρ (scompile e) s =
      match seval ρ e with
      | .ok m => .ok (m :: s)
      | .error d => .error (.eval d) := by
  induction e generalizing s with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    rw [scompile, append, ih]
    simp only [seval]
    cases seval ρ c <;> rfl
  | add l r ihL ihR =>
    rw [scompile, List.append_assoc, append, ihL]
    simp only [seval]
    cases seval ρ l with
    | error d => rfl
    | ok a =>
      change runScale ρ (scompile r ++ [.base .add]) (a :: s) = _
      rw [append, ihR]
      cases seval ρ r with
      | error d => rfl
      | ok b =>
        change runScale ρ [.base .add] (b :: a :: s) =
          match addMatrices a b with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d)
        simp only [runScale, stepScale, step]
        cases addMatrices a b <;> rfl
  | scale a c ih =>
    rw [scompile, append, ih]
    simp only [seval]
    cases seval ρ c <;> rfl

theorem soptimized_after (append : ScaleAppend) (preserve : SoptPreserves)
    (ρ : Env) (e : SExpr) (s : Stack) (k : List ScaleInstr) :
    runScale ρ (scompile (sopt e) ++ k) s =
      match seval ρ e with
      | .ok m => runScale ρ k (m :: s)
      | .error d => .error (.eval d) := by
  calc runScale ρ (scompile (sopt e) ++ k) s
      = (runScale ρ (scompile (sopt e)) s >>= runScale ρ k) := append ρ _ k s
    _ = ((match seval ρ (sopt e) with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d)) >>= runScale ρ k) := by
        rw [scompile_stack append]
    _ = _ := by
        rw [preserve]
        cases seval ρ e <;> rfl

def zeroScaled : SExpr := .scale 0 (.add (.var "x") (.lit B))

def zeroOnD : Observation := .error (.eval (.shapeMismatch (3, 1) (2, 3)))

theorem zeroScaled_onD :
    observeStack (runScale ρD (scompile zeroScaled) []) = zeroOnD := by
  decide

theorem zeroScaled_onA :
    observeStack (runScale ρA (scompile zeroScaled) []) =
      .ok [((2, 3), [[0, 0, 0], [0, 0, 0]])] := by
  decide

theorem scale_append_holds : ScaleAppend := by
  intro ρ first second stack
  induction first generalizing stack with
  | nil => rfl
  | cons instr code ih =>
    simp only [List.cons_append, runScale]
    cases stepScale ρ instr stack with
    | error reason => rfl
    | ok next => exact ih next

theorem sopt_preserves : SoptPreserves := by
  intro ρ e
  have law :
      ∀ c, seval ρ (Chapter05.scancel c) = (seval ρ c).map Chapter01.transpose := by
    intro c
    cases c with
    | trans d =>
      change seval ρ d = ((seval ρ d).map Chapter01.transpose).map Chapter01.transpose
      cases seval ρ d with
      | error δ => rfl
      | ok m =>
        change Except.ok m = Except.ok (Chapter01.transpose (Chapter01.transpose m))
        rw [Chapter01.transpose_twice]
    | lit m => rfl
    | var x => rfl
    | add l r => rfl
    | scale a e => rfl
  induction e with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    change seval ρ (Chapter05.scancel (Chapter05.swalk Chapter05.scancel c)) =
      (seval ρ c).map Chapter01.transpose
    rw [law]
    change (seval ρ (sopt c)).map Chapter01.transpose = _
    rw [ih]
  | add l r ihL ihR =>
    change seval ρ (.add (sopt l) (sopt r)) = _
    simp only [seval]
    rw [ihL, ihR]
  | scale a c ih =>
    change (seval ρ (sopt c)).map (Chapter01.scaleMatrix a) = _
    rw [ih]
    rfl

theorem soptimized_after_closed (ρ : Env) (e : SExpr) (s : Stack) (k : List ScaleInstr) :
    runScale ρ (scompile (sopt e) ++ k) s =
      match seval ρ e with
      | .ok m => runScale ρ k (m :: s)
      | .error d => .error (.eval d) :=
  soptimized_after scale_append_holds sopt_preserves ρ e s k
```

## C07-LENGTH
%%%
tag := "sol-C07-LENGTH"
%%%

A leaf gives one instruction and has size 1, so both leaf cases are `rfl`. For $`T(c)`, the code is that of $`c` followed by one instruction, and the size is that of $`c` plus 1. For $`l+r`, `compile` lists the code of $`l` first and `rightFirst` the code of $`r` first, but in both the length is the sum of the two lengths plus 1. `omega` closes these equations with the induction hypotheses, and for `rightFirst` it also reorders the sum. On paper, the two transposes of $`E` that optimization removes are the two missing instructions. Both translations have the same length, so a length cannot tell a correct translation from the swapped one of §7.5.

```lean -keep
theorem compile_length (e : Expr) : (compile e).length = size e := by
  induction e with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    simp only [compile, size, List.length_append, List.length_singleton]
    omega
  | add l r ihL ihR =>
    simp only [compile, size, List.length_append, List.length_singleton]
    omega

theorem rightFirst_length (e : Expr) : (rightFirst e).length = size e := by
  induction e with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    simp only [rightFirst, size, List.length_append, List.length_singleton]
    omega
  | add l r ihL ihR =>
    simp only [rightFirst, size, List.length_append, List.length_singleton]
    omega
```

```lean -show
end Chapter07
```
