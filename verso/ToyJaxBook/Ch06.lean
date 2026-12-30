import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Ch05

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "A Stack Machine and Sequential Execution" =>
%%%
tag := "ch06"
file := "chapter-06"
%%%

:::chapterGuide
*In this chapter.* Define a machine that runs one instruction at a time on a stack of matrices, run instruction sequences by hand, and prove that running two sequences one after the other is the same as running them joined.

*Prerequisites.* Chapters 1, 2 and 5.

*Next.* Chapter 7 translates every expression into instructions for this machine and proves that the translation keeps the value and the first error.
:::

*Lean 4* · [The Lean file of this chapter](lean/Ch06.html) · [All Lean sources](lean/index.html) · Module `Chapter06` · 7 exercises & homework (`C06-OPERANDS`–`C06-DEPTH`)

:::keyTerms
Term :: Symbol / Lean :: Meaning :: First use
Stack :: $`s`, `Stack` :: `List Matrix` storing intermediate values with the top matrix at the head :: §6.1–6.2
Instruction :: `Instr`, `step` :: One stack operation (`.load`, `.push`, `.transpose`, `.add`) :: §6.2
Instruction sequence :: $`p, q`, `run` :: Flat `List Instr` executed left-to-right via `Except.bind` (`>>=`) :: §6.1, §6.3
Stack underflow :: `VMError.stackUnderflow n` :: Machine failure raised when an instruction finds fewer than `n` matrices on the stack :: §6.2
Initial stack :: `stack : Stack` :: Starting stack before a run; generalized across list induction with `generalizing` :: §6.4–6.5
:::

A compiler does not compute the value of an expression. It writes instructions for a machine that reads them one after another, and that machine has no tree to climb: when it reads the right operand of an addition, the value of the left operand must already be stored somewhere.

*Where do intermediate values live when a tree is read as one line of instructions?*

If the evaluator of Chapter 2 is an idealized interpreter, the machine of this chapter is an idealized processor. We keep intermediate values on a stack, define one instruction step (Definition 6.1) and the run of an instruction sequence (Definition 6.2), and prove that a run can be cut between any two instructions (Theorem 6.3).

:::figureDiagram "ch06-stack-trace"
Step-by-step stack-machine execution of `G(E) = [load x, push B, add, transpose, transpose]` on initial stack `[D]` in `ρ_A`. Use the tabs above the figure to step through each instruction.
:::

:::table +header
*
  * Aspect
  * Expression evaluator (`eval`, Ch 2)
  * Stack machine (`run`, Ch 6)
*
  * Program representation
  * Nested syntax tree `Expr`
  * Flat linear list `List Instr`
*
  * Where intermediate matrices live
  * Implicitly in Lean's host call stack during recursion
  * Explicitly at the head of `Stack = List Matrix` (`b :: a :: rest`)
*
  * Failure modes
  * Only `EvalError.shapeMismatch p q`
  * `VMError.eval d` *or* `VMError.stackUnderflow n`
*
  * Composition law
  * Structural subexpression bind `(eval ρ l).bind ...`
  * Sequential cut `run ρ (p ++ q) s = (run ρ p s >>= run ρ q)` (`run_append`)
:::

The chapter uses the following results.

:::table +header
*
  * Number
  * Statement
  * Lean name
*
  * Definition 1.3
  * An environment gives every name a matrix.
  * `Env`
*
  * Theorem 1.5
  * Transposing a matrix twice gives it back: $`τ(τ(m))=m`.
  * `transpose_twice`
*
  * Definitions 2.1 and 2.2
  * `addMatrices a b` is the entrywise sum when the shapes agree, and otherwise $`\mathrm{error}(\mathrm{mismatch}(p,q))` with $`p` the shape of the left operand.
  * `addMatrices`, `EvalError`
*
  * §2.4
  * `observe` shows the result of an expression as a shape and its rows, or as the error.
  * `observe`
*
  * Theorem 5.3
  * $`\mathrm{opt}(e)≈e` for every expression $`e`. Since $`\mathrm{opt}(E)=x+⟨B⟩`, the two have the same value and the same first error in every environment.
  * `opt_equiv`
:::

```lean -show
namespace Chapter06

open Chapter01 (Matrix transpose transpose_twice view scaleMatrix)
open Chapter02 (Env EvalError addMatrices observe)
open Chapter04 (A B D ρA ρD sumExpr bigE)
```

# Where intermediate values are kept
%%%
tag := "intermediate-values"
%%%

Write the optimized expression $`x+⟨B⟩` as three instructions. `load x` reads the value of $`x` from the environment, `push B` takes the matrix $`B` written in the instruction itself, and `add` adds two values. The first two each put one matrix on the *stack*, and `add` takes both off and puts their sum back. An instruction sees only the stack and the environment, so the value of $`x` must wait on the stack while `push B` runs. A machine built this way is a *stack machine*.

We write a stack as a list whose first element is the top. $`[]` is the empty stack, and $`m::s` puts $`m` on top of $`s`. So $`[B,A]` is $`B::A::[]`. On $`[B,A]`, `add` takes $`B` as the right operand and $`A` as the left one, because the left value was computed first and lies below. The order shows in errors. Chapter 2 reports the left shape first, so the machine must pass the lower value as the first argument of `addMatrices`.

The running example is that of Chapters 4 and 5. $`ρ_A` maps $`x` to $`A`, $`ρ_D` maps $`x` to $`D`, and both map every other name to $`D`. Every name has a value, so `load` never fails, and no instruction changes the environment.

:::table +header
*
  * Matrix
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
:::

Run the three instructions in $`ρ_A` on a stack that already holds $`D`. After `load x` the stack is $`[A,D]`, and after `push B` it is $`[B,A,D]`. `add` adds $`A` and $`B` entrywise: the rows are $`[−2+1,−1+1,0+1]=[−1,0,1]` and $`[1+1,2+1,3+1]=[2,3,4]`. The result is $`[S,D]`, and the $`D` below was never read. The same happens on every *initial stack* $`s`:

$$`s → A::s → B::A::s → S::s`

The expression $`E` has two more transposes, so its code is five instructions: the three above and then `transpose` twice. `transpose` replaces the top $`m` by $`τ(m)`. From $`[S,D]` the first gives $`[τ(S),D]`, where $`τ(S)` has the rows $`[−1, 2], [0, 3], [1, 4]`. The second gives back $`[S,D]`, as Theorem 1.5 predicts. Such a list of instructions is an *instruction sequence*. Like a stack, it is read from its first element.

When a nested *expression tree* such as $`⟨B⟩+(x+⟨B⟩)` is flattened into one line of *instructions*, the *stack* takes over the job that temporary variable names perform in register-style intermediate code. Instead of binding explicit names $`t_1:=B`, $`t_2:=ρ(x)`, $`t_3:=B`, $`t_4:=t_2+t_3`, and $`t_5:=t_1+t_4` and proving that later bindings never overwrite $`t_1`, the *stack machine* keeps live temporaries as unnamed slots above the caller's *initial stack* $`s`. While the inner sum pushes $`A` and $`B` and collapses them to $`S`, the outer left value $`B` waits undisturbed right above $`s`. Throughout execution the *environment* $`ρ` remains a read-only lookup table, whereas the stack evolves linearly at every *instruction*.

:::table +header
*
  * Flattened step
  * Named-temporary view
  * Stack state on initial stack $`s` in $`ρ_A`
*
  * Start
  * caller frame live
  * $`s`
*
  * `push B` (outer left)
  * $`t_1 := B`
  * $`B :: s`
*
  * `load x` (inner left)
  * $`t_2 := A` ($`t_1` live)
  * $`A :: B :: s`
*
  * `push B` (inner right)
  * $`t_3 := B` ($`t_1, t_2` live)
  * $`B :: A :: B :: s`
*
  * `add` (inner sum)
  * $`t_4 := t_2 + t_3 = S` ($`t_1` live)
  * $`S :: B :: s`
*
  * `add` (outer sum)
  * $`t_5 := t_1 + t_4 = B + S`
  * $`(B + S) :: s`
:::

# The transition of one instruction
%%%
tag := "instruction-step"
%%%

We write $`\mathrm{step}\ ρ\ i\ s` for executing one instruction $`i` on the stack $`s` in the environment $`ρ`. The result $`\mathrm{ok}(t)` reads "the instruction finished and left $`t`", and $`\mathrm{error}(d)` reads "the instruction could not finish because of $`d`". Two things can go wrong: the stack may hold too few values, or an addition may meet two different shapes.

*Definition 6.1 (Instructions and one step).* There are four *instructions*: `load x`, `push m`, `transpose` and `add`. A stack is a finite list of matrices. A machine error is either $`\mathrm{stackUnderflow}(n)`, where $`n` is the number of operands the instruction needs, or $`\mathrm{eval}(d)`, where $`d` is the error of Definition 2.2, unchanged. One step is given by the table.

:::table +header
*
  * Instruction
  * Stack and premise
  * Result
*
  * `load x`
  * $`s`
  * $`\mathrm{ok}(ρ(x)::s)`
*
  * `push m`
  * $`s`
  * $`\mathrm{ok}(m::s)`
*
  * `transpose`
  * $`m::s`
  * $`\mathrm{ok}(τ(m)::s)`
*
  * `transpose`
  * $`[]`
  * $`\mathrm{error}(\mathrm{stackUnderflow}(1))`
*
  * `add`
  * $`b::a::s`, `addMatrices a b` is $`\mathrm{ok}(m)`
  * $`\mathrm{ok}(m::s)`
*
  * `add`
  * $`b::a::s`, `addMatrices a b` is $`\mathrm{error}(d)`
  * $`\mathrm{error}(\mathrm{eval}(d))`
*
  * `add`
  * $`[]` or $`[m]`
  * $`\mathrm{error}(\mathrm{stackUnderflow}(2))`
:::

The rows of `add` read in two stages: (1) take the right value $`b` and the left value $`a` from the top, then (2) compare their shapes with `addMatrices a b`. A stack with fewer than two values fails at (1) with a *stack underflow*. The 2 in $`\mathrm{stackUnderflow}(2)` is the number of operands that `add` needs, not the number missing. A shape mismatch fails at (2), and the machine wraps the error $`d` of the addition as $`\mathrm{eval}(d)`. Here `eval` only names an error constructor. Nothing evaluates an expression again.

The pattern $`b::a::s` reads two entries and calls the rest $`s`, so it matches longer stacks too. On $`[D,B,A]` we get $`b=D`, $`a=B` and $`s=[A]`. $`A` and $`B` lower down could be added, but `add` does not search the stack. It takes $`B` and $`D` and fails with $`\mathrm{mismatch}(2×3,\,3×1)`.

The table runs `load x`, `push B` and `add` from the empty stack in two environments, and a sequence without `push B` once. Each cell is the stack after the instruction of its column.

:::table +header
*
  * Environment and instruction sequence
  * After `load x`
  * After `push B`
  * Result of `add`
*
  * $`ρ_A`, three instructions
  * $`[A]`
  * $`[B,A]`
  * $`\mathrm{ok}([S])`
*
  * $`ρ_D`, three instructions
  * $`[D]`
  * $`[B,D]`
  * $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`
*
  * $`ρ_A`, `[load x, add]`
  * $`[A]`
  * No instruction
  * $`\mathrm{error}(\mathrm{stackUnderflow}(2))`
:::

In the second row, `add` receives the left $`D` with 3 rows and the right $`B` with 2 rows. `addMatrices D B` fails, and the error holds the shapes in that order. It is the first error that Definition 2.4 gives for $`x+⟨B⟩` in $`ρ_D`. In the third row, $`[A]` does not match $`b::a::s`, so `addMatrices` is never called.

In Lean the four instructions are the constructors of `Instr`, `Stack` is a name for `List Matrix`, and the two constructors of `VMError` are the two causes of failure.

```lean (name := machine)
inductive Instr where
  | load (name : String)
  | push (matrix : Matrix)
  | transpose
  | add

abbrev Stack := List Matrix

inductive VMError where
  | stackUnderflow (needed : Nat)
  | eval (reason : EvalError)
  deriving Repr, DecidableEq
```

The function `step` follows the table of Definition 6.1 row by row. `step ρ` takes an instruction and then a stack.

```lean (name := step)
def step (ρ : Env) : Instr → Stack → Except VMError Stack
  | .load name, stack => .ok (ρ name :: stack)
  | .push m, stack => .ok (m :: stack)
  | .transpose, m :: rest => .ok (transpose m :: rest)
  | .transpose, [] => .error (.stackUnderflow 1)
  | .add, right :: left :: rest => do
    let sum ← (addMatrices left right).mapError VMError.eval
    return sum :: rest
  | .add, _ => .error (.stackUnderflow 2)
```

The order of the two `add` clauses matters. Lean tries the clauses from the top, and a stack with two or more entries matches both, so the clause that reads two entries comes first. The success and the shape failure share that clause. `mapError VMError.eval` wraps only an error and leaves a successful sum to be pushed. `right :: left :: rest` is the order in which values come off the stack, and `addMatrices left right` is the order in which the source adds them.

# Running an instruction sequence
%%%
tag := "run-sequence"
%%%

A sequence runs its instructions one at a time. If no instruction is left, the current stack is the result. Otherwise the first instruction runs. If it succeeds, the rest runs on the new stack, and if it fails, its error is the result of the whole sequence.

*Definition 6.2 (Running an instruction sequence).* $`\mathrm{run}\ ρ\ p\ s` is the result of running the instruction sequence $`p` from the initial stack $`s` in the environment $`ρ`. In the rules, $`ε` is the empty sequence `[]`, and $`i::p` is the instruction $`i` followed by the sequence $`p`.

$$`\dfrac{}{\mathrm{run}\ ρ\ ε\ s = \mathrm{ok}(s)}\;\textsf{Nil}\qquad \dfrac{\mathrm{step}\ ρ\ i\ s = \mathrm{ok}(t)}{\mathrm{run}\ ρ\ (i::p)\ s = \mathrm{run}\ ρ\ p\ t}\;\textsf{Ok}\qquad \dfrac{\mathrm{step}\ ρ\ i\ s = \mathrm{error}(d)}{\mathrm{run}\ ρ\ (i::p)\ s = \mathrm{error}(d)}\;\textsf{Err}`

The table runs the five instructions of $`E` in $`ρ_A` on $`[D]`. Each row is one use of a rule. Its stack is the initial stack of the next row, and the instructions already run are no longer written.

:::table +header
*
  * Instructions still to run
  * Current stack
  * Rule applied and next stack
*
  * `[load x, push B, add, transpose, transpose]`
  * $`[D]`
  * $`\textsf{Ok}`, $`[A,D]`
*
  * `[push B, add, transpose, transpose]`
  * $`[A,D]`
  * $`\textsf{Ok}`, $`[B,A,D]`
*
  * `[add, transpose, transpose]`
  * $`[B,A,D]`
  * $`\textsf{Ok}`, $`[S,D]`
*
  * `[transpose, transpose]`
  * $`[S,D]`
  * $`\textsf{Ok}`, $`[τ(S),D]`
*
  * `[transpose]`
  * $`[τ(S),D]`
  * $`\textsf{Ok}`, $`[S,D]`
*
  * `[]`
  * $`[S,D]`
  * $`\textsf{Nil}`, returns $`\mathrm{ok}([S,D])`
:::

The stacks are computed from the top row down, but the result is decided in the last row. *Nil* returns $`\mathrm{ok}([S,D])` for the empty sequence, and each *Ok* above it says that its run has the same result as the row below. Run on the empty stack in $`ρ_D`, the same code takes two *Ok* steps to $`[B,D]`, and then `add` fails. *Err* returns $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`, and the two transposes never run.

Every use of *Ok* leaves a shorter sequence, and *Nil* and *Err* stop. Definition 6.1 also gives each instruction and stack exactly one result. So `run` can be a recursive function on lists rather than a relation. In the `do` block, `let next ← step ρ instr stack` binds the $`t` of *Ok*, and an error is returned at once, as in the evaluator of §2.4.

```lean (name := run)
def run (ρ : Env) : List Instr → Stack → Except VMError Stack
  | [], stack => .ok stack
  | instr :: code, stack => do
    let next ← step ρ instr stack
    run ρ code next
```

In Lean the code of the optimized expression is `foldedCode` and the code of $`E` is `originalCode`. `shortCode` leaves out `push B`. `++` appends two lists, as in Chapter 0.

```lean (name := codes)
def foldedCode : List Instr := [.load "x", .push B, .add]
def originalCode : List Instr := foldedCode ++ [.transpose, .transpose]
def shortCode : List Instr := [.load "x", .add]
```

```lean
def S : Matrix := ⟨2, 3, fun i j => A.entry i j + B.entry i j⟩

#guard view S == ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard view (transpose S) == ((3, 2), [[-1, 2], [0, 3], [1, 4]])
#guard observe ρA bigE == .ok (view S)
#guard observe ρA sumExpr == .ok (view S)
#guard observe ρD bigE == .error (.shapeMismatch (3, 1) (2, 3))
#guard observe ρD sumExpr == .error (.shapeMismatch (3, 1) (2, 3))
```

The first two rows of the table in §6.2 hold on every initial stack, and Lean checks them for an arbitrary stack `rest`. The third row needs the empty stack: on $`[B]` the same code adds $`A` and $`B` and succeeds. `rfl` unfolds `run` and `step` as we did by hand, until both sides are the same term.

```lean (name := folded_runs)
example (rest : Stack) : run ρA foldedCode rest = .ok (S :: rest) := rfl

example (rest : Stack) :
    run ρD foldedCode rest = .error (.eval (.shapeMismatch (3, 1) (2, 3))) := rfl

example : run ρA shortCode [] = .error (.stackUnderflow 2) := rfl
```

A `Matrix` holds its entries as a function, so Lean cannot print it or compare two of them with `==`. As `observe` does for expressions, `observeStack` shows each matrix of a successful stack as its shape and rows, and keeps an error as it is. Chapter 7 compares runs in this form.

```lean
inductive Observation where
  | ok (stack : List ((Nat × Nat) × List (List Int)))
  | error (reason : VMError)
  deriving Repr, DecidableEq

def observeStack : Except VMError Stack → Observation
  | .ok stack => .ok (stack.map view)
  | .error err => .error err
```

```lean
#guard observeStack (run ρA [.add] [D, B, A]) ==
  .error (.eval (.shapeMismatch (2, 3) (3, 1)))
#guard observeStack (run ρA foldedCode [D]) == .ok [view S, view D]
#guard observeStack (run ρA shortCode [B]) == .ok [view S]
```

# Appended runs
%%%
tag := "run-append"
%%%

Append one `transpose` to the optimized code and run it in $`ρ_A` on $`[D]`. We know that the first three instructions leave $`[S,D]`, so it should be enough to run `transpose` on $`[S,D]`. In $`ρ_D` the first three fail, and the appended instruction should not change that error. Theorem 6.3 gives both facts, for every sequence cut at every place.

Two operations appear in the statement. For lists, $`[]++q=q` and $`(i::p)++q=i::(p++q)` (Chapter 0). For results, $`\mathrm{ok}(t) >>= f` is $`f(t)` and $`\mathrm{error}(d) >>= f` is $`\mathrm{error}(d)`: a success is passed on, and an error is returned unchanged. Lean provides `>>=` on `Except`, and a `do` block is written with it.

:::annotatedFormula
$`\forall s,\quad \mathrm{run}\ \rho\ (p \mathbin{+\!+} q)\ s \;=\; \bigl(\mathrm{run}\ \rho\ p\ s \;\gg\!=\; \mathrm{run}\ \rho\ q\bigr)`

*Prefix run (`run ρ p s`)*: executes the front sequence $`p` starting from initial stack $`s`, either halting early with `.error err` or producing an updated stack `.ok t`.

*Monadic seam (`>>=`)*: if $`p` failed, short-circuits without running $`q` (`run_append_error`); if $`p` succeeded with `.ok t`, hands `t` as the new initial stack to `run ρ q`.
:::

*Proof strategy.* Fix `ρ` and the suffix `q`, and induct on the prefix list `p` while *generalizing the initial stack `s`* (`induction first generalizing stack with`). Generalizing `s` is indispensable: in the `cons instr code` step, executing `instr` transforms `stack` into a *different* stack `next` (for example, `ρ x :: stack`), so the tail `code` requires the induction hypothesis instantiated at `next`, not at the original `stack`!

*Theorem 6.3 (Sequential execution).* For every environment $`ρ`, instruction sequences $`p,q` and initial stack $`s`:

$$`\mathrm{run}\ ρ\ (p++q)\ s = (\mathrm{run}\ ρ\ p\ s >>= \mathrm{run}\ ρ\ q)`

The left side joins the instructions and runs them once. The right side runs the *prefix* $`p`, and only if it succeeds runs the *suffix* $`q` on the stack that $`p` leaves. The suffix is the code that follows. We fix $`ρ` and $`q` and use induction on $`p` (§2.5, here on a list), with an induction hypothesis that holds for every initial stack.

_Proof._ _Case $`p=[]`._ The left side is $`\mathrm{run}\ ρ\ q\ s`. On the right, $`\mathrm{run}\ ρ\ []\ s=\mathrm{ok}(s)` by *Nil*, and `>>=` passes $`s` to the run of $`q`.

_Case $`p=i::p'`._ Since $`(i::p')++q=i::(p'++q)`, both sides first run $`i` on $`s`. If $`\mathrm{step}\ ρ\ i\ s=\mathrm{error}(d)`, both sides are $`\mathrm{error}(d)`: the left by *Err*, the right by *Err* and then `>>=`, which returns the error. If $`\mathrm{step}\ ρ\ i\ s=\mathrm{ok}(t)`, *Ok* runs the rest of each side on $`t`, and the two sides become the two sides of

$$`\mathrm{run}\ ρ\ (p'++q)\ t = (\mathrm{run}\ ρ\ p'\ t >>= \mathrm{run}\ ρ\ q)`

This is the induction hypothesis for $`p'` at the stack $`t`. □

The induction hypothesis is used at $`t`, not at $`s`. After `load x`, $`t=ρ(x)::s` is longer than $`s`, and after `transpose` the top has changed. A hypothesis stated only for the one stack $`s` would say nothing about $`t`. So the statement must hold for every initial stack, and the induction must keep that generality (§6.5).

*Corollary 6.4 (Instructions after an error do not run).* If $`\mathrm{run}\ ρ\ p\ s=\mathrm{error}(d)`, then $`\mathrm{run}\ ρ\ (p++q)\ s=\mathrm{error}(d)` for every $`q`.

_Proof._ By Theorem 6.3 the left side is $`\mathrm{error}(d) >>= \mathrm{run}\ ρ\ q`, which is $`\mathrm{error}(d)`. □

*Err* stops a run when its first instruction fails. The corollary says the same for a failure anywhere in the prefix. In $`ρ_D` the optimized code fails, so the code of $`E`, which appends two transposes to it, fails with the same error.

# Generalizing the initial stack in Lean
%%%
tag := "generalize-stack"
%%%

In the Lean statement the initial stack is the variable `stack`. `induction first` alone would keep it fixed, and the hypothesis `ih` would speak only about that one stack. `induction first generalizing stack` makes `ih` a statement for every stack. The environment `ρ` and the suffix `second` stay fixed, since one step changes neither.

In the case `cons instr code ih`, `simp only [List.cons_append, run]` brings the first instruction to the front of the joined list and unfolds `run` once on both sides. Both sides then contain `step ρ instr stack`. `cases step ρ instr stack with` splits on its result without asking which instruction `instr` is. The table shows the goal after each tactic. The goals are written on one line, with `;` between the lines of a `do` block, and `ih` is the same throughout.

:::table +header
*
  * Tactic
  * Goal afterwards
*
  * (start of the case)
  * `⊢ run ρ (instr :: code ++ second) stack = run ρ (instr :: code) stack >>= run ρ second`
*
  * `simp only [List.cons_append, run]`
  * `⊢ (do let next ← step ρ instr stack; run ρ (code ++ second) next) = (do let next ← step ρ instr stack; run ρ code next) >>= run ρ second`
*
  * `cases step ρ instr stack with`, branch `error reason`
  * The same goal with `Except.error reason` for `step ρ instr stack`. Both sides compute to `Except.error reason`, so `rfl` closes it.
*
  * `cases step ρ instr stack with`, branch `ok next`
  * The same goal with `Except.ok next`. It computes to `run ρ (code ++ second) next = run ρ code next >>= run ρ second`, which is `ih next`.
:::

```lean (name := run_append)
theorem run_append (ρ : Env) (first second : List Instr) (stack : Stack) :
    run ρ (first ++ second) stack =
      (run ρ first stack >>= run ρ second) := by
  induction first generalizing stack with
  | nil => rfl
  | cons instr code ih =>
    simp only [List.cons_append, run]
    cases step ρ instr stack with
    | error reason => rfl
    | ok next => exact ih next
```

The lines match the paper proof. `nil => rfl` is the case $`p=[]`, `error reason => rfl` is a failing first instruction, and `ok next => exact ih next` uses the induction hypothesis at the new stack $`t`, here called `next`.

Without `generalizing stack`, the failing case is still `rfl`. In the successful case, however, `ih` is about `stack` while the goal is about `next`. The fragment below records with `fail_if_success` that `exact ih` does not close the goal. It then closes the goal with the finished theorem, so that the file can be checked.

```lean (name := fixed_stack_pitfall)
example (ρ : Env) (first second : List Instr) (stack : Stack) :
    run ρ (first ++ second) stack =
      (run ρ first stack >>= run ρ second) := by
  induction first with
  | nil => rfl
  | cons instr code ih =>
    simp only [List.cons_append, run]
    cases step ρ instr stack with
    | error reason => rfl
    | ok next =>
      fail_if_success exact ih
      exact run_append ρ code second next
```

Tracing one concrete two-*instruction* prefix makes the failure in `fixed_stack_pitfall` tangible. Take `first = [.load "x", .push B]`, `second = [.add]`, and starting *stack* `stack = [D]` in $`ρ_A`. After the head *instruction* `.load "x"` succeeds, `step ρA (.load "x") [D]` returns `.ok [A, D]`, so the remaining tail `[.push B]` runs from `next = [A, D]`, not from `[D]`. Compare what the unstrengthened and strengthened *induction hypothesis* provide at that exact point.

:::table +header
*
  * Proof choice
  * Available hypothesis `ih` for tail `[.push B]`
  * Matches goal at `next = [A, D]`?
*
  * Fixed `stack = [D]` (`induction first with`)
  * `run ρA ([.push B] ++ [.add]) [D] = run ρA [.push B] [D] >>= run ρA [.add]`
  * No — locked to `[D]`, whereas `.load "x"` changed the stack to `[A, D]`
*
  * Generalized `stack` (`induction first generalizing stack with`)
  * `∀ s', run ρA ([.push B] ++ [.add]) s' = run ρA [.push B] s' >>= run ρA [.add]`
  * Yes — instantiating `s' := [A, D]` (`ih [A, D]`) closes the goal at once
:::

Corollary 6.4 is `run_append_error`. It rewrites with Theorem 6.3 and with the failing prefix `h`, and `rfl` computes the `>>=` of an error. Chapter 7 uses both theorems.

```lean (name := run_append_error)
theorem run_append_error (ρ : Env) (first second : List Instr)
    (stack : Stack) (err : VMError) (h : run ρ first stack = .error err) :
    run ρ (first ++ second) stack = .error err := by
  rw [run_append, h]
  rfl
```

Now the code of $`E`. In $`ρ_A` we cut it after the optimized code, replace the prefix by its known result, and compute the two transposes. `change` shows the goal that remains, $`τ(τ(S))` on top against $`S`, and Theorem 1.5 closes it. In $`ρ_D` the prefix fails, and Corollary 6.4 finishes at once.

```lean (name := original_runs)
example (rest : Stack) : run ρA originalCode rest = .ok (S :: rest) := by
  have h : run ρA foldedCode rest = .ok (S :: rest) := rfl
  rw [originalCode, run_append, h]
  change Except.ok (transpose (transpose S) :: rest) = .ok (S :: rest)
  rw [transpose_twice]

example (rest : Stack) :
    run ρD originalCode rest = .error (.eval (.shapeMismatch (3, 1) (2, 3))) :=
  run_append_error ρD foldedCode [.transpose, .transpose] rest _ rfl
```

So the two codes written by hand leave the same value on success and the same error on failure, as Theorem 5.3 says of $`E` and $`x+⟨B⟩`. A person chose these codes for one expression. Chapter 7 defines a function that writes the code of every expression and proves the same for all of them.

# Going further
%%%
tag := "ch06-going-further"
%%%

The main line ends with Corollary 6.4. This section shows what a hand translation cannot do, how a machine with its operands reversed gives itself away, and how a successful run changes the depth of the stack.

## The limits of translation by hand
%%%
tag := "translation-by-hand"
%%%

For $`x+T(T(⟨B⟩))` a hand translation pushes $`A`, then $`B`, transposes $`B` twice and adds. The two transposes change only the top, so $`A` waits below them. In general the code of a right operand starts on a stack that already holds the left value. A theorem about the code of a subexpression must therefore hold for every initial stack. A statement about the empty stack, or about stacks of one fixed depth, cannot be used there.

Appending the same `[add]` to the optimized code shows the other side. Theorem 6.3 lets us name the result of the first three instructions and look at the appended `add` separately.

:::table +header
*
  * Environment and initial stack
  * Result of the first three instructions
  * After the appended `add`
*
  * $`ρ_A`, $`[]`
  * $`\mathrm{ok}([S])`
  * $`\mathrm{error}(\mathrm{stackUnderflow}(2))`
*
  * $`ρ_D`, $`[]`
  * $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`
  * Returns the error of the first three instructions unchanged
*
  * $`ρ_A`, $`[D]`
  * $`\mathrm{ok}([S,D])`
  * $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`
*
  * $`ρ_A`, $`[B]`
  * $`\mathrm{ok}([S,B])`
  * $`\mathrm{ok}([B+S])`
:::

In the first row the appended `add` finds only $`S`. In the second the earlier addition fails, and nothing runs after it. The third row shows the same error as the second, but it comes from the appended `add`, which adds the left $`D` and the right $`S`. A result does not record which instruction failed. In the fourth row the $`B` of the initial stack becomes an operand, and the sum has the rows $`[0, 1, 2], [3, 4, 5]`. The code after a prefix starts on the stack that the prefix leaves, and what it takes from that stack is up to that code.

```lean
#guard observeStack (run ρA (foldedCode ++ [.add]) []) == .error (.stackUnderflow 2)
#guard observeStack (run ρD (foldedCode ++ [.add]) []) ==
  .error (.eval (.shapeMismatch (3, 1) (2, 3)))
#guard observeStack (run ρA (foldedCode ++ [.add]) [D]) ==
  .error (.eval (.shapeMismatch (3, 1) (2, 3)))
#guard observeStack (run ρA (foldedCode ++ [.add]) [B]) ==
  .ok [((2, 3), [[0, 1, 2], [3, 4, 5]])]
#guard observeStack (run ρA [.load "x", .push B, .transpose, .transpose, .add] []) ==
  .ok [view S]
```

## A machine with its operands reversed
%%%
tag := "operand-order"
%%%

Suppose a machine took its operands in the wrong order. One successful run would not show it. The code `[push B, load x, add]` computes $`B+A` in $`ρ_A`, and entrywise addition commutes, so the sum is still $`S`. In $`ρ_D` the same code adds $`B` and $`D` and fails with $`\mathrm{mismatch}(2×3,\,3×1)`, the shapes in the opposite order. Only a failing run tells the two orders apart, which is why §6.1 fixed the order of the operands by the order in errors.

```lean (name := reversedRuns)
def reversedCode : List Instr := [.push B, .load "x", .add]

#eval observeStack (run ρA reversedCode [])
#eval observeStack (run ρD reversedCode [])
```

```leanOutput reversedRuns
Chapter06.Observation.ok [((2, 3), [[-1, 0, 1], [2, 3, 4]])]
```

```leanOutput reversedRuns
Chapter06.Observation.error (Chapter06.VMError.eval (Chapter02.EvalError.shapeMismatch (2, 3) (3, 1)))
```

## The depth of the stack
%%%
tag := "stack-depth"
%%%

Each instruction that succeeds changes the number of values on the stack by a fixed amount. `load` and `push` add one, `transpose` keeps the number, and `add` takes two and puts one back. The sum of these amounts over a sequence is its net effect.

```lean (name := effect)
def effect : Instr → Int
  | .load _ | .push _ => 1
  | .transpose => 0
  | .add => -1

def netEffect : List Instr → Int
  | [] => 0
  | i :: code => effect i + netEffect code

example : netEffect foldedCode = 1 := rfl
example : netEffect originalCode = 1 := rfl
example : netEffect shortCode = 0 := rfl
```

If $`\mathrm{run}\ ρ\ p\ s=\mathrm{ok}(t)`, then the length of $`t` is the length of $`s` plus the net effect of $`p`. The optimized code and the code of $`E` both have net effect 1, and they leave one value on top of their initial stack. The converse fails. `shortCode` has net effect 0, but its `add` comes before there are two values, so it fails on the empty stack. The homework [C06-DEPTH](chapter-06/index.html#C06-DEPTH) proves the equation with `omega`. Chapter 7 shows that the generated code of every expression, when it succeeds, leaves exactly one value.

# Summary
%%%
tag := "ch06-summary"
number := false
%%%

The numbered definitions and theorems of this chapter:

:::table +header
*
  * Number
  * Statement
  * Lean name
*
  * Definition 6.1
  * Four instructions, stacks, machine errors, and the result of one step.
  * `Instr`, `Stack`, `VMError`, `step`
*
  * Definition 6.2
  * A run executes the instructions from the front and stops at the first error.
  * `run`
*
  * Theorem 6.3
  * $`\mathrm{run}\ ρ\ (p++q)\ s = (\mathrm{run}\ ρ\ p\ s >>= \mathrm{run}\ ρ\ q)` for every initial stack $`s`.
  * `run_append`
*
  * Corollary 6.4
  * If $`p` fails with $`\mathrm{error}(d)`, then $`p++q` fails with the same $`\mathrm{error}(d)`.
  * `run_append_error`
:::

The Lean constructs of this chapter, in the order of the sections. The last column says whether a construct is new here or applies one from an earlier chapter in a new way.

:::table +header
*
  * Construct
  * What it does
  * Status
*
  * `List`, `[]`, `::`, `++` for instructions and stacks
  * A sequence and a stack are lists, read from their first element.
  * Chapter 0, applied in §6.2 and §6.3
*
  * `Except.mapError`
  * Changes only the error of a result; a success is kept.
  * New
*
  * `>>=` on `Except`
  * Passes a success to a function and returns an error unchanged; a `do` block is written with it.
  * New
*
  * `induction first generalizing stack with`
  * Structural induction on a list, with an induction hypothesis for every value of `stack`.
  * Induction from Chapter 2; `generalizing` is new in the main text (the homework C03-DET used one)
*
  * `List.cons_append`
  * `(a :: as) ++ bs = a :: (as ++ bs)`; brings the first instruction of a joined list to the front.
  * New
*
  * `cases step ρ instr stack with`
  * Splits on a computed result and replaces it everywhere in the goal.
  * Chapter 4, applied in §6.5
*
  * `fail_if_success tac`
  * Succeeds only if `tac` fails; records a tactic that does not apply.
  * Chapter 5, applied in §6.5
*
  * `omega` with lengths as integers
  * Closes a linear equation between lengths and net effects.
  * Chapter 0, applied in C06-DEPTH (§6.6.3)
:::

The practice problems of this chapter are in the [Exercises](chapter-06/index.html#ch06-exercises) and [Homework](chapter-06/index.html#ch06-homework) sections.

::::proofExercise "Board exercise — Why step pops b :: a :: rest with the right operand on top"
Trace `p = [.load "x", .push B, .add]` on initial stack `[A]` in environment `ρ_D` (`x ↦ D` of shape $`3\times 1`, `B` of shape $`2\times 3`, `A` of shape $`2\times 3`). Write down the stack right before `.add`, what `.add` returns, and what buggy error `.add` would report if `step` matched `a :: b :: rest` instead of `b :: a :: rest`.

1. Starting from `[A]`, `.load "x"` pushes `D` to give `[D, A]`, and `.push B` pushes `B` on top to give `[B, D, A]` right before `.add`.
2. Because `step` matches `b :: a :: rest` with `b = B` (top, right operand) and `a = D` (second, left operand) and `rest = [A]`, it calls `addMatrices D B` and reports `.error (.eval (.shapeMismatch (3, 1) (2, 3)))` — matching `eval ρD (x + ⟨B⟩)`!
3. If `step` instead matched `a :: b :: rest`, it would call `addMatrices B D` and report `.shapeMismatch (2, 3) (3, 1)`, reversing the source error's shapes even though successful sums `A + B = B + A` would hide the bug!
::::

# Further reading
%%%
tag := "ch06-further"
number := false
%%%

* Xavier Leroy, [_The Formal Verification of Compilers_](https://xavierleroy.org/courses/DSSS-2017/slides.pdf), lecture slides, DeepSpec Summer School, 2017, slides 19–23, “The IMP virtual machine”. A machine with a list of instructions, a program counter, a store and a stack of integers that holds intermediate results.
* Tobias Nipkow and Gerwin Klein, [_Concrete Semantics with Isabelle/HOL_](https://concrete-semantics.org/), Springer, 2014, §3.3 “Stack Machine and Compilation”. A stack machine defined by recursion on instruction lists, with the same lemma about appended lists.
* Anne Baanen, Alexander Bentkamp, Jasmin Blanchette, Xavier Généreux, Johannes Hölzl and Jannis Limperg, [_The Hitchhiker's Guide to Logical Verification_](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf), 2026 desktop edition, §5.7 “Lists” and §7.2 “Two Operations and Three Laws”. Induction on lists with `generalizing`, and the operation `>>=`.

# Exercises
%%%
tag := "ch06-exercises"
number := false
%%%

These are hand runs of the machine and short Lean proofs that use the definitions of the main text directly. Write on paper first, before you solve them in Lean. Copying a starter file and running the checker work as described at the head of the [Chapter 1 exercises](chapter-01/index.html#ch01-exercises).

## C06-OPERANDS · What is there right before `add`? ★
%%%
tag := "C06-OPERANDS"
%%%

Write on paper the stack right before `add` in three runs. Write stacks from the top.

* (1a) Run `[load x, add]` on the empty stack. With `x = A`, one value is pushed.
* (1b) With `x = D`, which two values are on the stack right before the `add` of the optimized code?
* (1c) Run the same optimized code with `x = A`. Write the two values right before `add` and the top after the run.

For each error, write the number of entries it required or the two shapes it compared, in order. In Lean, prove the theorems `operands_short`, `operands_mismatch` and `operands_sum`, which state the results of the three runs.

```
cp -n exercises/06/C06-OPERANDS.lean MyC06Operands.lean
python3 check_exercise.py C06-OPERANDS MyC06Operands.lean
```

Hint: does $`[A]` have the form $`b::a::s`? If not, which row of Definition 6.1 applies? With two values, the lower one is the first argument of `addMatrices`, and `rfl` checks all three equations.

[Solution ↓](chapter-06/index.html#sol-C06-OPERANDS)

## C06-PREPARE · Preparation code and the instructions that follow ★
%%%
tag := "C06-PREPARE"
%%%

`prepare` consists of the first two instructions of the optimized code. What remains when preparation finishes on the initial stack `[D]`? Append `combine` to compute the sum on that stack and then transpose it. Check also where the `D` that was there from the start ends up.

In Lean, prove `prepare_on_D` first. In `prepare_then_combine`, instead of recomputing the stack after preparation, split the run in two with Theorem 6.3 and then use the result you just proved.

```
cp -n exercises/06/C06-PREPARE.lean MyC06Prepare.lean
python3 check_exercise.py C06-PREPARE MyC06Prepare.lean
```

Hint: `rw [run_append]` turns `run ρA (prepare ++ combine) [D]` into `run ρA prepare [D] >>= run ρA combine`. Which equation can then replace the prefix?

[Solution ↓](chapter-06/index.html#sol-C06-PREPARE)

## C06-FAILURE · The same code that follows, two places of failure ★
%%%
tag := "C06-FAILURE"
%%%

Append `[add]` to the optimized code and run it on the empty stack. In which of the two environments does the first `add` fail? For the other environment, write the stack on which the run succeeds up to the first `add`, and predict the error that the next `add` will raise.

In Lean, prove the two equations `failure_on_A` and `failure_on_D` using Theorem 6.3 or Corollary 6.4.

```
cp -n exercises/06/C06-FAILURE.lean MyC06Failure.lean
python3 check_exercise.py C06-FAILURE MyC06Failure.lean
```

Hint: where the prefix succeeds, split with `run_append`, state the result of the prefix with `have` and rewrite with it. Where it fails, give `run_append_error` the error equation of the prefix, proved by `rfl`.

[Solution ↓](chapter-06/index.html#sol-C06-FAILURE)

# Homework
%%%
tag := "ch06-homework"
number := false
%%%

C06-SCALE, C06-APPEND and C06-POSITION extend the machine, and C06-DEPTH proves a property of the machine of the main text. Copying a starter file and checking it work as in the exercises.

We add to the machine an instruction `scale a` that holds an integer `a`. As in the homework of Chapter 1, scalar multiplication keeps the numbers of rows and columns and multiplies the value at each coordinate by `a`. Only the machine is extended here, not the expressions or the evaluation rules of the earlier chapters.

The extended machine shared by C06-SCALE, C06-APPEND and C06-POSITION is shown below. In `ScaleInstr`, `base i` wraps an instruction `i` of the main text, and `stepScale` executes it with the `step` of the main text. `scale a` multiplies the single matrix on top by `a`. `runScale` is Definition 6.2 with only the one-step function replaced by `stepScale`. The homework of Chapter 7 uses these definitions as they are.

```lean
inductive ScaleInstr where
  | base (instr : Instr)
  | scale (factor : Int)

def stepScale (ρ : Env) : ScaleInstr → Stack → Except VMError Stack
  | .base instr, stack => step ρ instr stack
  | .scale a, m :: rest => .ok (scaleMatrix a m :: rest)
  | .scale _, [] => .error (.stackUnderflow 1)

def runScale (ρ : Env) : List ScaleInstr → Stack → Except VMError Stack
  | [], stack => .ok stack
  | instr :: code, stack => do
    let next ← stepScale ρ instr stack
    runScale ρ code next
```

## C06-SCALE · Scalar multiplication of one value ★★
%%%
tag := "C06-SCALE"
%%%

First write the paper rules for `scale a` on the empty stack and on `m :: rest`, with the result of each rule. In the extended type, `base i` runs an existing instruction with the `step` of the main text. What happens in each rule when the factor is 0? Why can no zero matrix be made on the empty stack, and when the stack holds a value, what decides the size of the zero matrix?

In Lean, confirm the paper rules with `stepScale`. `scale_empty` and `scale_top` are the two rules, and `scale_zero_empty` and `scale_zero_top` are the cases with factor 0.

```
cp -n exercises/06/C06-SCALE.lean MyC06Scale.lean
python3 check_exercise.py C06-SCALE MyC06Scale.lean
```

Hint: whose numbers of rows and columns does `scaleMatrix 0 m` keep? On the empty stack, where could that matrix come from?

[Solution ↓](chapter-06/index.html#sol-C06-SCALE)

## C06-APPEND · Proving Theorem 6.3 again ★★★
%%%
tag := "C06-APPEND"
%%%

Prove the same equation as Theorem 6.3 for `runScale`. In the induction step, do not unfold `stepScale` to treat instructions one by one. Instead, say which expression's two results are enough to consider. For each of the two cases, write one sentence on how it handles the new instruction on the empty stack and on a nonempty stack.

In Lean, prove `runScale_append`.

```
cp -n exercises/06/C06-APPEND.lean MyC06Append.lean
python3 check_exercise.py C06-APPEND MyC06Append.lean
```

Hint: in the proof of `run_append` in §6.5, what should `run` and `step` each be replaced by? What must be generalized so that the induction hypothesis can be used for every initial stack?

[Solution ↓](chapter-06/index.html#sol-C06-APPEND)

## C06-POSITION · Where the preparing instruction goes ★
%%%
tag := "C06-POSITION"
%%%

What does `[load x, scale 0]` leave when the initial stack is `[]`? What happens if the two instructions are swapped? For the swapped order, explain the result by connecting the result of the first step with the error branch of Theorem 6.3.

In Lean, prove the two results of runs `position_load_first` and `position_scale_first`.

```
cp -n exercises/06/C06-POSITION.lean MyC06Position.lean
python3 check_exercise.py C06-POSITION MyC06Position.lean
```

Hint: in the swapped order, which stack does the first instruction `scale 0` receive? If that step is an error, what does `runScale` do with the remaining instructions?

[Solution ↓](chapter-06/index.html#sol-C06-POSITION)

## C06-DEPTH · The depth of the stack after a run ★★
%%%
tag := "C06-DEPTH"
%%%

§6.6.3 counted, with the functions `effect` and `netEffect`, how a successful run changes the depth of the stack. Prove the count in Lean. Lengths are compared as integers, because `add` lowers the depth.

1. One instruction: if `step ρ i s = .ok t`, then the length of `t` is the length of `s` plus `effect i` (`step_length`).
1. A sequence: if `run ρ p s = .ok t`, then the length of `t` is the length of `s` plus `netEffect p` (`run_length`).
1. On paper: `shortCode` has net effect 0. Why does part 2 say nothing about its run on the empty stack?

```
cp -n exercises/06/C06-DEPTH.lean MyC06Depth.lean
python3 check_exercise.py C06-DEPTH MyC06Depth.lean
```

Hint: for part 1, split with `cases i` and then on the stack; for `add` with two values, split on `addMatrices a b` as well. For part 2, use induction on `p` generalizing `s` as in §6.5, and let `omega` combine `step_length` with the induction hypothesis.

[Solution ↓](chapter-06/index.html#sol-C06-DEPTH)

# Solutions
%%%
tag := "ch06-solutions"
number := false
%%%

The Lean block of each solution fills in the `sorry` of the starter file. Placed after the `import` and `open` lines at the head of the starter file, it passes the checker.

## C06-OPERANDS
%%%
tag := "sol-C06-OPERANDS"
%%%

The stacks right before `add` are $`[A]`, $`[B,D]` and $`[B,A]`. In (1a), $`[A]` does not match the two-entry pattern, so the result is `stackUnderflow 2`. The 2 is the two entries that `add` requires. In (1b), the left value is $`D` and the right value is $`B`, so the error is $`\mathrm{mismatch}(3×1,\,2×3)`. In (1c), both values are 2×3, and the top after the run is $`S`. All three equations are computations by unfolding definitions, so `rfl` closes them.

```lean -keep
theorem operands_short : run ρA shortCode [] = .error (.stackUnderflow 2) := rfl

theorem operands_mismatch :
    run ρD foldedCode [] = .error (.eval (.shapeMismatch (3, 1) (2, 3))) := rfl

theorem operands_sum : run ρA foldedCode [] = .ok [S] := rfl
```

## C06-PREPARE
%%%
tag := "sol-C06-PREPARE"
%%%

When preparation finishes, the stack is $`[B,A,D]`. The two combining instructions pass through $`[S,D]` and arrive at $`[τ(S),D]`. The $`D` that was there from the start stays at the bottom throughout. The second proof splits at the boundary between `prepare` and `combine` with `run_append`, replaces the prefix with `prepare_on_D`, and computes only the two remaining instructions.

```lean -keep
def prepare : List Instr := [.load "x", .push B]
def combine : List Instr := [.add, .transpose]

theorem prepare_on_D : run ρA prepare [D] = .ok [B, A, D] := rfl

theorem prepare_then_combine :
    run ρA (prepare ++ combine) [D] = .ok [transpose S, D] := by
  rw [run_append, prepare_on_D]
  rfl
```

## C06-FAILURE
%%%
tag := "sol-C06-FAILURE"
%%%

In $`ρ_A`, the first sum leaves $`[S]`, and the second `add` fails with a stack underflow. In $`ρ_D`, the shape error of the first `add` is the final result. No stack arises on which the second `add` could start. The first proof rewrites with the success equation `h` of the prefix and computes the one remaining `add`, and the second proof gives Corollary 6.4, `run_append_error`, the failure equation of the prefix.

```lean -keep
theorem failure_on_A :
    run ρA (foldedCode ++ [.add]) [] = .error (.stackUnderflow 2) := by
  have h : run ρA foldedCode [] = .ok [S] := rfl
  rw [run_append, h]
  rfl

theorem failure_on_D :
    run ρD (foldedCode ++ [.add]) [] =
      .error (.eval (.shapeMismatch (3, 1) (2, 3))) :=
  run_append_error ρD foldedCode [.add] [] _ rfl
```

## C06-SCALE
%%%
tag := "sol-C06-SCALE"
%%%

On `m :: rest` the result is `ok (scaleMatrix a m :: rest)`. On `[]` the result is `error (stackUnderflow 1)`. With factor 0 the two rules apply unchanged. Even multiplying by 0 reads one matrix and makes the zero matrix of its shape. The empty stack has no value to supply that shape. When the stack holds a value, the shape of the top matrix decides the size of the zero matrix.

```lean -keep
theorem scale_empty (ρ : Env) (a : Int) :
    stepScale ρ (.scale a) [] = .error (.stackUnderflow 1) := rfl

theorem scale_top (ρ : Env) (a : Int) (m : Matrix) (rest : Stack) :
    stepScale ρ (.scale a) (m :: rest) = .ok (scaleMatrix a m :: rest) := rfl

theorem scale_zero_empty : stepScale ρA (.scale 0) [] = .error (.stackUnderflow 1) :=
  scale_empty ρA 0

theorem scale_zero_top : stepScale ρA (.scale 0) [A, D] = .ok [scaleMatrix 0 A, D] :=
  scale_top ρA 0 A [D]
```

## C06-APPEND
%%%
tag := "sol-C06-APPEND"
%%%

If the first instruction is `scale a` and the stack is empty, `stepScale` returns `error`, so the proof goes to the error branch. If the stack is `m :: rest`, it goes to the success branch, and `scaleMatrix a m :: rest` is put into the induction hypothesis. The proof looks only at the two results of `stepScale`, so it can be written with the same lines as the theorem in the main text.

```lean -keep
theorem runScale_append (ρ : Env) (first second : List ScaleInstr) (stack : Stack) :
    runScale ρ (first ++ second) stack =
      (runScale ρ first stack >>= runScale ρ second) := by
  induction first generalizing stack with
  | nil => rfl
  | cons instr code ih =>
    simp only [List.cons_append, runScale]
    cases stepScale ρ instr stack with
    | error reason => rfl
    | ok next => exact ih next
```

## C06-POSITION
%%%
tag := "sol-C06-POSITION"
%%%

Running `load x` first pushes `A`, and `scale 0` leaves a single 2×3 zero matrix. In the swapped order the first instruction fails with a stack underflow, so the run never reaches `load x`. Splitting `[scale 0, load x]` as `[scale 0] ++ [load x]`, the prefix is an error, so the error branch of the theorem returns that error unchanged. Both equations close by computation.

```lean -keep
theorem position_load_first :
    runScale ρA [.base (.load "x"), .scale 0] [] = .ok [scaleMatrix 0 A] := rfl

theorem position_scale_first :
    runScale ρA [.scale 0, .base (.load "x")] [] = .error (.stackUnderflow 1) := rfl
```

## C06-DEPTH
%%%
tag := "sol-C06-DEPTH"
%%%

In part 1 each row of Definition 6.1 that succeeds is one case. `load` and `push` add one entry, and `transpose` replaces one. A successful `add` takes $`b` and $`a` and pushes one sum, so the length goes from that of the rest plus 2 to that of the rest plus 1. The failing rows contradict the assumption `h`. Part 2 follows the proof of Theorem 6.3. A failing first instruction contradicts `h`, and a successful one gives `step_length` for the first step and the induction hypothesis at the new stack `u`.

For part 3: on the empty stack `shortCode` fails, so its run is never `.ok t`, and part 2 does not apply. The net effect counts what a successful run does; whether the run succeeds depends on the depth before each instruction.

```lean -keep
theorem step_length {ρ : Env} {i : Instr} {s t : Stack} (h : step ρ i s = .ok t) :
    (t.length : Int) = s.length + effect i := by
  cases i with
  | load x => cases h; simp [effect]
  | push m => cases h; simp [effect]
  | transpose =>
    cases s with
    | nil => cases h
    | cons m rest => cases h; simp [effect]
  | add =>
    match s with
    | [] => cases h
    | [m] => cases h
    | b :: a :: rest =>
      cases hm : addMatrices a b with
      | error d => simp [step, hm, Except.mapError] at h; cases h
      | ok m =>
        simp [step, hm, Except.mapError] at h
        cases h
        simp [effect]
        omega

theorem run_length {ρ : Env} {p : List Instr} {s t : Stack} (h : run ρ p s = .ok t) :
    (t.length : Int) = s.length + netEffect p := by
  induction p generalizing s with
  | nil => cases h; simp [netEffect]
  | cons i code ih =>
    simp only [run] at h
    cases hs : step ρ i s with
    | error d => rw [hs] at h; cases h
    | ok u =>
      rw [hs] at h
      have h1 := step_length hs
      have h2 := ih h
      simp only [netEffect]
      omega
```

```lean -show
end Chapter06
```
