import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Ch05

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "A Stack Machine and Instruction Sequences" =>
%%%
tag := "ch06"
file := "chapter-06"
%%%

:::chapterGuide
*In this chapter.* Define a stack machine and its one-step transitions, trace instruction sequences on non-empty stacks, and prove the sequential execution theorem `run_append` by generalizing the initial stack.

*Prerequisites.* Chapter 4 expressions and semantic equivalence, plus basic list induction.

*Next.* Chapter 7 defines code generation `compile` and proves end-to-end correctness with optimization and continuations.
:::

*Lean 4* · [ToyJaxBook.Core.Ch06](lean/Ch06.html) (stack machine and runs) · [All Lean sources](lean/index.html)

In Chapter 5 we folded $`E=T(T(x+⟨B⟩))` to $`x+⟨B⟩`. Theorem 5.2 told us that the two expressions have the same value and the same first error. The evaluator that read the expression found the value of $`x` on the left of the addition, then carried that value down the right side to read $`B`. If the evaluator is a calculator that climbs up and down a tree, the machine in this chapter is a calculator that reads one line at a time and piles the values it is still working with on a desk. After the machine reads $`x` and moves to the next line, where is that value? What must the line after the addition receive? To answer these two questions we first have to fix what the machine takes and what it leaves behind when it executes one instruction.

This chapter opens Part 2. So far we have studied one source language, the expressions; now we build the target language they will be translated into, sequences of machine instructions. By the end of this chapter you can define the execution of a stack machine that piles up matrices, both as rules on paper and as Lean functions, use it to predict the stack or the error that an instruction sequence leaves, and prove by induction with a generalized initial stack the sequential execution theorem, which says that splitting an instruction sequence in two and running the parts one after the other gives the same result.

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

Let us write the folded expression $`x+⟨B⟩` as three lines. The first line, `load x`, reads the value of $`x` from the environment. The second line, `push B`, takes the matrix $`B` that is stored in the instruction itself. Each of these two lines puts one matrix on the stack. Starting from the empty stack, we put the value $`A` of $`x` on it and then $`B` on top, so when the third line `add` starts, $`B` is on top and $`A` directly below. The third line takes both values off and puts their sum in their place. The machine finds the two operands of the addition using only the current line and the stack. Leroy's lectures on compiler verification also read instructions one line at a time and keep intermediate integers on a stack. In this chapter we pile up matrices in the same way and let an addition fail with a shape error. [Leroy, _The Formal Verification of Compilers_, slides 19–23](https://xavierleroy.org/courses/DSSS-2017/slides.pdf#page=25)

We write a stack as a list, starting from the top. $`[]` is the empty stack, and $`m::s` is the stack obtained by placing $`m` on top of an existing stack $`s`. The stack $`B::A::[]` from above is also written $`[B,A]`. When `add` runs on this stack, $`A` is the left operand and $`B` the right one. The reason is that the source computed the left value $`A` first, and the right value $`B`, obtained later, was placed on top of it. This convention shows up in errors as well. In Chapter 2, an addition of mismatched shapes reported the left shape first. For the machine to report the same error, it must take values from the top but pass the value taken from lower down as the first argument of `addMatrices`.

We reuse the matrices of Chapter 4. The environments $`ρ_A` and $`ρ_D` differ only in the value of $`x`. $`ρ_A` maps $`x` to $`A`, $`ρ_D` maps $`x` to $`D`, and both map every other name to $`D`. The environment from which `load` reads a name is the environment of Definition 3.1. Every name has a value, so looking up a name always succeeds, and no instruction changes the environment.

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

Now let us start with one sheet, $`D`, on the desk. After the first two lines we have $`[B,A,D]`. `add` takes the upper two sheets and computes $`A[i,j]+1` at each coordinate. The first row is $`[−2+1,−1+1,0+1]=[−1,0,1]` and the second row is $`[1+1,2+1,3+1]=[2,3,4]`. Placing the sum $`S` on the stack gives $`[S,D]`. While the three lines ran, the $`D` of the initial stack stayed below $`A`, the first value put on it. That is why `add` never reached down to $`D` in this run. Whatever the initial stack is, the same process fits on one line.

With `load x`, `push B`, `add` in this order: $`s → A::s → B::A::s → S::s`.

Let us write the three lines as one list of instructions. The convention is that the instruction sequence $`[\mathrm{load}\ x,\mathrm{push}\ B,\mathrm{add}]` is read from its leftmost item, and that the leftmost item of the stack $`[B,A,D]` is its top. A list of instructions and a list of matrices share this way of writing order. The machine reads the two lists for different reasons. The head of the instruction sequence is the work to do now, and the head of the stack is the first value that work can take. For example, reading `push B` makes the instruction sequence one line shorter and the stack one entry longer.

The original expression $`E` has two more transpositions after the sum. The stack machine's `transpose` replaces the single value on top by $`τ(m)`, the matrix with its rows and columns swapped. The first transposition receives $`[S,D]` and produces $`[τ(S),D]`, whose top has the three rows $`[−1, 2], [0, 3], [1, 4]`. The second transposition swaps the coordinates once more and restores $`[S,D]`. If a shape error had occurred before the sum, there would be no stack at all for the first transposition to receive. Once we write this fact as a rule, one method explains what is passed to the next line, both on success and on error.

# The transition of one instruction, executed by hand
%%%
tag := "instruction-step"
%%%

We write $`\mathrm{step}\ ρ\ i\ s` for the computation that executes one instruction $`i` on the stack $`s` in the environment $`ρ`. A result $`\mathrm{ok}(t)` reads "the instruction finished and the stack is now $`t`". A result $`\mathrm{error}(d)` reads "the instruction could not finish because of $`d`". Success hands a stack to the next instruction, and an error hands over the reason for stopping. For example, when `add` receives $`[B,D]` in $`ρ_D`, the cause of the error is the shapes of the two matrices. If the same instruction is read on the empty stack, there is no matrix to take, so the machine never reaches the step that compares shapes.

*Definition 6.1 (Transition of one instruction).* There are four instructions: `load x`, `push m`, `transpose` and `add`. A stack is a finite list of matrices. An execution error is $`\mathrm{stackUnderflow}(n)` or $`\mathrm{eval}(d)`. In the first error, $`n` is the total number of operands that the instruction requires. In the second error, $`d` is the $`\mathrm{mismatch}(p,q)` reported by the source addition, unchanged. The transition of each instruction is as follows.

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

Let us spell out the case of an addition with two matrices. (1) The machine secures the right value $`b` and the left value $`a` from the top, and (2) compares the shapes of the two matrices with `addMatrices a b`, the same function as in Chapter 2. If (1) holds, there is no stack underflow, but (2) can still fail. If both axes have equal lengths, the machine places the new matrix $`m`, the entrywise sum, on top of $`s`. If even one axis differs, the machine gets the addition's error $`d` and wraps it in `eval` of the machine error. Here `eval` is just the name of an error constructor. Nothing evaluates the source expression again.

The addition rule can also be read as a pattern on stacks. $`b::a::s` does not say that the whole stack holds exactly two matrices. It reads two entries and calls the rest $`s`, so it applies to stacks of three or more entries as well. For $`[D,B,A]` we get $`b=D`, $`a=B` and $`s=[A]`. Further down there are $`A` and $`B`, which could be added to each other, but the two values that `add` receives are $`B` and $`D`. The instruction does not search the stack for a pair of matching shapes, so the result is $`\mathrm{mismatch}(2×3,\,3×1)`. Having three values only decides whether the stack is too short.

The next table derives three runs, one line at a time. The third run starts on the empty stack with an instruction sequence that lacks `push B`. Each cell shows the stack left behind after the instruction of its column succeeds.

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

Applying Definition 6.1 to the first row gives $`\mathrm{step}\ ρ_A\ (\mathrm{load}\ x)\ []=\mathrm{ok}([A])` and $`\mathrm{step}\ ρ_A\ (\mathrm{push}\ B)\ [A]=\mathrm{ok}([B,A])`. Reading the last stack as $`B::A::[]` fixes the arguments of the addition rule as $`a=A` and $`b=B`. Both $`A` and $`B` are 2×3, so we get $`\mathrm{step}\ ρ_A\ \mathrm{add}\ [B,A]=\mathrm{ok}([S])`. If the stack starts as a symbol $`s`, the two rules that push leave $`s` untouched underneath, and only the last line replaces the top two entries. So the computation of the first row does not depend on the choice $`s=[]`.

The second row reads $`D` successfully and pushes $`B` as usual. The addition rule receives the left $`D` with 3 rows and the right $`B` with 2 rows, so `addMatrices D B` fails. The machine returns an error holding the shapes $`(3×1,\,2×3)` in this order. The cause is the same as that of the failure of $`x+⟨B⟩` under Definition 3.1. In the third row, $`[A]` does not match $`b::a::s`, so `addMatrices` cannot be called. The 2 in `stackUnderflow 2` is not the count of missing values. It is the total of two entries that `add` requires. Reading `add` on the empty stack gives the same 2.

What shape error occurs when the numbers of rows agree and only the numbers of columns differ? In $`[τ(S),D]`, the left value $`D` that `add` reads is 3×1 and the right value $`τ(S)` is 3×2. In the definition of `addMatrices`, both have 3 rows, so the first check passes. The column counts are 1 and 2, so the second check returns $`\mathrm{mismatch}(3×1,\,3×2)`. For $`[B,D]` above, the row check already produced $`\mathrm{mismatch}(3×1,\,2×3)`.

If we changed the checks to compare columns first, each of the two inputs would still give the same error as before. A shape error holds the complete shapes of the left and the right matrix. Which axis was checked first is visible only in the definition of `addMatrices`. What the results of runs can tell apart is `stackUnderflow 2` and a shape error wrapped in `eval`. If the stack lacks two values, `add` returns a stack underflow, and it calls `addMatrices` only after securing two values.

A machine with the operand order reversed is hard to detect from a single successful run. Running the code `[push B, load x, add]` in $`ρ_A` computes $`B+A` from $`[A,B]`. Integer addition at each coordinate is commutative, so the sum is still $`S`. Running the same code in $`ρ_D` attempts $`B+D` on $`[D,B]`, and the error changes to $`(2×3,\,3×1)`. So $`ρ_D` is a counterexample to the claim that the two codes give the same execution results. Putting the wrong transition `addMatrices right left` into the original code yields the same counterexample. Only by explaining both why the sums agree on success and why the order changes on error can we verify the operand convention.

In Lean the four instructions are the constructors of `Instr`, and `Stack` is a name for a list of matrices. The `[]` and `::` of `List Matrix` correspond exactly to the empty stack and to pushing one entry on paper. With the same list type as `List Instr`, the elements are instructions. The empty list is written the same way for both lists, and Lean decides which one is meant from the expected type. The two constructors of `VMError` distinguish the causes of errors.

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

We turn the transitions of Definition 6.1 into the function `step`. `step ρ` takes an instruction and then a stack.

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

For addition, the function first tests `right :: left :: rest`, and the `.add, _` that follows takes the remaining cases. Both patterns can match when the stack has two or more entries, so their order matters. If the row with the underscore came first, even a stack with two values on top would be caught by that first row. The success rule and the shape-failure rule of addition share a single branch of the code. `mapError VMError.eval` turns only the cause of failure $`d` into `.eval d`, and leaves a successful sum $`m` as it is so that `m :: rest` can be built.

The two patterns of `transpose` do not overlap. $`m::s` and $`[]` cover every stack. The part to read with care is the pattern and the arguments of `add`. `right :: left :: rest` is the order in which values are taken from the stack, and `addMatrices left right` is the order in which the source adds them. `step` accepts stacks of every length. When operands are missing, it returns a stack underflow error.

# Running an instruction sequence
%%%
tag := "run-sequence"
%%%

Definition 6.1 gives the result of one line. Now suppose `load x` in $`ρ_A` has left $`[A]`. We must decide who hands that stack to the next instruction, `push B`. If a finite instruction sequence is empty, there is nothing to change, and the current stack is returned as a success. If instructions remain, the first line runs. Only when that line succeeds can the remaining lines run on the new stack. If the current line fails with an error, that error is at once the result of the whole sequence.

*Definition 6.2 (Running an instruction sequence).* $`\mathrm{run}\ ρ\ p\ s` is the result of running the instruction sequence $`p` from the initial stack $`s`, reading the environment $`ρ`. In the rules below, $`ε` is the empty instruction sequence `[]`, and $`i::p` means one instruction $`i` followed by the remaining instruction sequence $`p`.

$$`\dfrac{}{\mathrm{run}\ ρ\ ε\ s = \mathrm{ok}(s)}\;\textsf{Nil}\qquad \dfrac{\mathrm{step}\ ρ\ i\ s = \mathrm{ok}(t)}{\mathrm{run}\ ρ\ (i::p)\ s = \mathrm{run}\ ρ\ p\ t}\;\textsf{Ok}\qquad \dfrac{\mathrm{step}\ ρ\ i\ s = \mathrm{error}(d)}{\mathrm{run}\ ρ\ (i::p)\ s = \mathrm{error}(d)}\;\textsf{Err}`

The stack $`t` in the premise of the *Ok* rule is determined by the first instruction. That stack can be called the final stack only when $`p` is empty, or when running $`p` happens to return the same stack. For example, the $`[A]` after `load x` is the initial stack of `push B`, and the $`[B,A]` after `push B` is the initial stack of `add`. Only when no instruction remains does *Nil* return $`[S]` as the final result. The *Err* rule need not ask what the first instruction of $`p` is. Its only premise is the error of the first instruction, and its conclusion contains no remaining run.

Let us run the five instructions of the original $`E` from the empty stack in $`ρ_D`. Two uses of *Ok* take us to `[add, transpose, transpose]` and $`[B,D]`. The result of `add` is now $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`, so we use *Err*. This derivation of three lines has no step that executes the two `transpose` instructions. The derivation for running `[load x, add]` on the empty stack also ends with *Err*. There, one *Ok* leads to $`[A]`, and the premise used is that one entry cannot start an addition. *Err* returns the cause of each of the two failures unchanged.

In a successful run, each *Ok* leaves the rest of the problem after executing one line. Consider running the five instructions on $`[D]` in $`ρ_A`. Each row of the table is one call of `run`. The list and the stack on the right appear together again in the next row. Instructions already executed on the left are not written in the next row.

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

The $`\mathrm{ok}([S,D])` in the last row is the answer for the empty instruction sequence. The *Ok* one row up copies that answer as the answer of the run that still had one transposition left. Climbing in the same way to the first row, the answer for the original five lines is also $`\mathrm{ok}([S,D])`. Deciding the result from the bottom of the table up does not mean reading the instructions in reverse. The stacks that go into the premises of the rows are read from top to bottom, and the equations that a successful result points to are read from bottom to top. To justify a complete run with the rules on paper is to be able to follow both directions.

Definition 6.2 has no case in which it is hard to tell how many more steps will run. Every successful recursive call makes the remaining list of instructions one entry shorter, and a failure or an empty list ends the calls. Moreover, for each stack and instruction, Definition 6.1 determines exactly one result. So instead of building a separate relation for running instruction sequences, we can define `run` as a recursive function on finite lists. With the rewrite relation of Chapter 4 we chose which subexpression's transpositions to remove first, but here the first instruction is fixed as the single head of the list.

In Lean's `do` notation, `let next ← step ρ instr stack` binds the $`t` of *Ok* to `next` and passes it on to the rest of the run. In the *Err* case, `next` is not bound and the error is returned. These two lines can also be written `step ρ instr stack >>= run ρ code`. Since `run ρ code` still lacks its initial stack argument, it fits the place of the function that receives the successful stack.

```lean (name := run)
def run (ρ : Env) : List Instr → Stack → Except VMError Stack
  | [], stack => .ok stack
  | instr :: code, stack => do
    let next ← step ρ instr stack
    run ρ code next
```

We write the instruction sequences of the folded and the original expression as Lean lists. The comparison sequence `shortCode` leaves out the instruction that pushes $`B` for the addition. `++` appends the right list to the end of the left one. The code of the original expression shares the first three lines of the folded code and then runs two more transpositions.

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

The success and the shape error of `foldedCode` are computed in the same way whatever lies below in the initial stack. The value `S` of the success is 2×3, the matrix whose entries are given by $`A[i,j]+B[i,j]`. In the stack underflow example the initial stack is given explicitly as `[]`. For instance, if the initial stack is $`[B]`, `shortCode` builds $`[A,B]`, and since both matrices are 2×3, it succeeds with $`[S]`. The same instruction sequence can give different results on different initial stacks.

```lean (name := folded_runs)
example (rest : Stack) : run ρA foldedCode rest = .ok (S :: rest) := rfl

example (rest : Stack) :
    run ρD foldedCode rest = .error (.eval (.shapeMismatch (3, 1) (2, 3))) := rfl

example : run ρA shortCode [] = .error (.stackUnderflow 2) := rfl
```

Let us see from the first equation why `rfl` checks both sides of the three equations. Unfolding `run` once makes the name lookup in `step` take out $`A`. The next unfolding pushes $`B`, and the addition passes the check that the lengths of both axes agree. Unfolding down to the empty instruction sequence gives the same term as `.ok (S :: rest)` on the right. In the second equation the shape check of the addition ends the computation early, and in the third the check of the stack pattern does. Lean follows, by unfolding definitions, the rules that we applied by hand. The first two equations run the folded code on an arbitrary initial stack `rest`. The third equation runs the short code on the empty stack. The theorem that follows leaves both the initial stack and the instruction sequence arbitrary.

:::disclosure
Checking in Lean · How results of runs are printed

A `Matrix` holds its entries as a function, so Lean cannot print a matrix as it is or compare two matrices with `==`. Just as `observe` in Chapter 2 turned the value of an expression into its `view` from Chapter 1, `observeStack` applies `view` to each matrix of a successful stack and turns it into a pair of a shape and a list of rows. It leaves errors unchanged. Chapter 7 also reads the results of runs as this `Observation`.

```lean
inductive Observation where
  | ok (stack : List ((Nat × Nat) × List (List Int)))
  | error (reason : VMError)
  deriving Repr, DecidableEq

def observeStack : Except VMError Stack → Observation
  | .ok stack => .ok (stack.map view)
  | .error err => .error err
```

Let us run the code with reversed operands from Section 4.2 in the two environments. A successful stack is printed from its top matrix down. In $`ρ_A` we get the shape and the two rows of the sum $`S`, and in $`ρ_D` an error that holds the shapes in the order $`(2×3,\,3×1)`.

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

In the same way we check the two shape errors of Section 4.2 and the run that appends a transposition to the folded code, starting from $`[D]`.

```lean
#guard observeStack (run ρA [.add] [D, B, A]) ==
  .error (.eval (.shapeMismatch (2, 3) (3, 1)))
#guard observeStack (run ρA [.add] [transpose S, D]) ==
  .error (.eval (.shapeMismatch (3, 1) (3, 2)))
#guard observeStack (run ρA foldedCode [D]) == .ok [view S, view D]
#guard observeStack (run ρA (foldedCode ++ [.transpose]) [D]) ==
  .ok [view (transpose S), view D]
```
:::

# Appended runs
%%%
tag := "run-append"
%%%

Suppose we append one transposition to the folded code and run it with $`ρ_A` and $`[D]`. We already know that the first three lines produce $`[S,D]`. We should then be able to get $`[τ(S),D]` by running only `transpose` on $`[S,D]`, without unfolding all four lines again from the start. With $`ρ_D` the result of the folded code is a shape error. The sequence with `transpose` appended after the sum must give the same error. The sequential execution theorem guarantees both computations, for a prefix that succeeds and for one that fails, whatever the length of the instruction sequences.

Appending one instruction sequence to another is written $`p++q`. For example, if $`p=[\mathrm{load}\ x,\mathrm{push}\ B]` and $`q=[\mathrm{add}]`, then $`p++q` is the folded code. On paper, two equations about the left list are enough to compute `++`. $`[]++q=q` and $`(i::p)++q=i::(p++q)`. The first instruction does not depend on what was appended on the right. Until the left list is used up, the first instruction keeps coming from the left list.

Chaining a function onto a computation that may return an error is written `>>=`. If the result is $`\mathrm{ok}(t)`, then $`\mathrm{ok}(t) >>= f` means $`f(t)`. If the result is $`\mathrm{error}(d)`, then $`\mathrm{error}(d) >>= f` is the same $`\mathrm{error}(d)`. For example, when the prefix hands over the stack $`[S,D]`, $`f` is the function "run the continuation code on the stack received", and when the prefix fails in $`ρ_D`, there is no stack to apply $`f` to. Lean provides these two equations as `>>=` on `Except`.

*Theorem 6.3 (Sequential execution).* For every environment $`ρ`, instruction sequences $`p,q` and initial stack $`s`, the following equation holds.

$$`\mathrm{run}\ ρ\ (p++q)\ s = (\mathrm{run}\ ρ\ p\ s >>= \mathrm{run}\ ρ\ q)`

The left side appends the instructions first and runs them once. The right side runs the prefix $`p` first and, only if it succeeds, passes the stack obtained to a run of $`q`. To show why the two computations agree, we run the first instruction of $`p` on the same stack on both sides and then compare the remaining instructions. We fix $`ρ` and $`q` and proceed by induction on $`p`, keeping the induction hypothesis usable for every initial stack.

*Empty instruction sequence.* If $`p=[]`, the left side is $`\mathrm{run}\ ρ\ q\ s`. The prefix on the right, $`\mathrm{run}\ ρ\ []\ s`, is $`\mathrm{ok}(s)` by *Nil* of Definition 6.2. Receiving a success, `>>=` passes $`s` to $`q`. So the right side is also $`\mathrm{run}\ ρ\ q\ s`. In this case we need not know what happens in $`q`. Both sides ask for exactly the same run of $`q`.

*Nonempty instruction sequence.* Let the prefix be $`i::p'`. The instruction sequence on the left is $`i::(p'++q)`, and the one that the right side runs first is $`i::p'`. Either way, $`i` runs in $`ρ` on the same stack $`s`. We consider separately the case in which $`\mathrm{step}\ ρ\ i\ s` is an error and the case in which it is a success.

*The first instruction fails.* Suppose $`\mathrm{step}\ ρ\ i\ s=\mathrm{error}(d)`. The left side is $`\mathrm{error}(d)` by *Err*. On the right side, the run of the prefix is $`\mathrm{error}(d)` by *Err*. The `>>=` that receives this error is the same $`\mathrm{error}(d)`. After the first instruction neither side has anything left to run, so we do not use the induction hypothesis.

*The first instruction succeeds.* Suppose $`\mathrm{step}\ ρ\ i\ s=\mathrm{ok}(t)`. By *Ok*, the left side runs $`p'++q` on $`t`. The right side first runs $`p'` on $`t` and connects the result to $`q` with `>>=`. The two expressions are exactly the equation obtained by putting $`t` into the induction hypothesis for $`p'`.

$$`\mathrm{run}\ ρ\ (p'++q)\ t = (\mathrm{run}\ ρ\ p'\ t >>= \mathrm{run}\ ρ\ q)`

The key point of the proof is why the initial stack has changed. If $`i` is `load x`, then $`t=ρ(x)::s`, so even the length differs. If $`i` is `transpose`, the length is the same, but the top may have become $`τ(m)`. Had we assumed the equation only for the one $`s` fixed at the start, we would have no reason to apply that assumption to the two runs to be compared on $`t`. Because the induction hypothesis is given for every stack, we get the equation above whatever stack $`t` is.

The equation still applies when we move the point where the run is cut in two. In $`ρ_D`, let $`p` be the first two instructions of the folded code and $`q` the final addition. Then $`p` succeeds with $`[B,D]`. So the right side of the theorem runs $`q` on that stack, and the shape error arises in $`q`. If instead we take all three instructions, including the one with the error, as a new $`p` and choose `[transpose]` as $`q`, the new $`p` fails and the new $`q` never starts. Both times the first three lines of code and the environment are the same. This is why a judgment "the prefix succeeded" must also state how far the instructions in the prefix go.

When three instruction sequences are appended several times, we again choose the boundaries between a prefix and the next part one at a time. If we append the transpositions to the folded code one at a time and supply $`ρ_A` and $`[D]`, two uses of Theorem 6.3 give $`[S,D]`, $`[τ(S),D]` and $`[S,D]` in turn. With $`ρ_D` at the same positions, the shape error of the first piece skips both remaining pieces. Choosing the boundaries of the pieces in a proof spares us from recomputing results of runs that we already know. What a long instruction sequence actually passes on is not the instruction sequence itself but the stack left by the success of the piece just before.

*Corollary (Instructions after an error do not run).* If running $`p` on $`s` gives $`\mathrm{error}(d)`, then appending any $`q` gives the same $`\mathrm{error}(d)`. Substituting the equation of the prefix into the right side of Theorem 6.3 gives $`\mathrm{error}(d) >>= \mathrm{run}\ ρ\ q`, and `>>=` on an error returns that error. Definition 6.2 skipped the rest when the first line failed. This corollary says that, whichever line inside the prefix failed, no part of what was appended starts at all.

# Generalizing the initial stack in Lean
%%%
tag := "generalize-stack"
%%%

How do we ask Lean for the induction hypothesis of Theorem 6.3? The stack argument `stack` of the theorem starts out in the context as a single value. `induction first` alone splits `first` with that value held fixed. `induction first generalizing stack` moves the initial stack back into the goal, so that the induction hypothesis for the shorter instruction sequence also takes a stack as an argument. What stays fixed in the theorem is the environment `ρ` and the continuation code `second`. Executing one instruction leaves both of them unchanged, and the induction step compares the same continuation code. Section 6.7 of [_The Hitchhiker’s Guide to Logical Verification_](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf) (2026 edition) also has an example in which a fixed variable cannot be replaced by a new value in the induction hypothesis.

The Lean proof separates the empty instruction sequence from a sequence with a first instruction. In the latter case `List.cons_append` exposes the first instruction of the appended list, so that the first instruction can be unfolded exactly once. Then unfolding `run` makes the first step visible on both sides, and the proof splits on the result of exactly that step.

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

:::disclosure
Lean 4 formalization · `Chapter06.run_append`

The companion module `ToyJaxBook.Core.Ch06` proves sequential execution of appended instruction sequences in `run_append`. [View full proof](lean/Ch06.html#run_append).
:::

Reading the cases of the prose proof alongside the Lean lines shows that `ih` is needed in only one place. The role of `simp only` is not to compute the shapes of an addition. It leaves `instr`, whose kind is not yet known, as it is and exposes the fact that `step ρ instr stack` is the same in both expressions. So after `cases step ρ instr stack` there is no need to prove four cases again, one for each kind of instruction.

:::table +header
*
  * What we did on paper
  * The corresponding Lean line
*
  * Induct on the left instruction sequence and allow every initial stack.
  * `induction first generalizing stack`
*
  * $`[]++q=q`, and the empty run passes on $`s`.
  * `| nil => rfl`
*
  * Expose the same first instruction in both runs.
  * `simp only [List.cons_append, run]`
*
  * Compare the same error arising in both expressions.
  * `| error reason => rfl`
*
  * Use the induction hypothesis of the remaining instruction sequence on the new stack $`t`.
  * `| ok next => exact ih next`
:::

Without `generalizing stack`, the case in which the first instruction fails is still `rfl`. The trouble comes when the first instruction succeeds. The equation stated by `ih` has the initial stack `stack`, while the stack in the goal is `next`. The example below confirms with `fail_if_success` that `exact ih` fails at that point. If you were proving Theorem 6.3 for the first time, there would be no `run_append` yet, and you would be stuck here. You would then have to go back to the induction step and specify `generalizing stack`. The last line of the example closes the remaining goal with the already proved `run_append`, so that the example file, including the failing spot, can be checked.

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

In actual computations we can split off a known chunk as an equation before unfolding `run` over a whole long list. If an equation saying that the prefix fails is already available, one split with Theorem 6.3 followed by rewriting the result of the prefix with `h` is enough. The theorem that Chapter 7 uses directly is `Chapter06.run_append`, and this corollary about errors is `Chapter06.run_append_error`. Both are in the module `Chapter06.Core`, together with the definition of the machine.

```lean (name := run_append_error)
theorem run_append_error (ρ : Env) (first second : List Instr)
    (stack : Stack) (err : VMError) (h : run ρ first stack = .error err) :
    run ρ (first ++ second) stack = .error err := by
  rw [run_append, h]
  rfl
```

Now let us put the two transpositions back into the original code. In the successful environment, we replace the prefix using the equation saying that the folded code leaves $`S::s`, and compute the stack consumed by the two remaining instructions. The new goal that `change` displays is an equation that turns the top $`τ(τ(S))` back into $`S`. The matrix law `transpose_twice`, Theorem 1.5 of Chapter 1, is used at that point. In the failing environment, we give the equation saying that the folded code yields a shape error to the corollary we just saw. The two transpositions at the end never start.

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

The proof of success actually computes the transposition rule of the suffix. The proof of the error uses the corollary that returns the same error whatever the suffix looks like. Putting the two computations together, we see that for these two instruction sequences, translated by hand from $`E` and from the folded expression, the values on the stack agree on success and the errors agree on failure. We have not yet given a method that translates an arbitrary expression into an instruction sequence.

# The limits of translation by hand
%%%
tag := "translation-by-hand"
%%%

For $`E`, choosing `load x` and `push B` was enough to prepare the two operands. If the right side held one more expression, the left value would have to be kept until the right value is ready. For example, translating $`x+T(T(⟨B⟩))` by hand pushes $`A` first, then $`B`, and then the two transpositions each change only the top and restore $`[B,A]`. The final addition still computes $`A+B`. In Chapter 7 the starting point for what must be proved about the translation of the right expression is not the empty stack. On a stack that already holds $`A`, the code for the right side must leave one more value on top. If we fix the depth of the right expression or the length of the initial stack, it is hard to get a theorem that can be used at that point.

Another thing that changes is the position where the same instruction sequence is appended. Let us append `[add]` to the folded code of three instructions. To know which line fails, we must tell apart the two occurrences of `add`. With Theorem 6.3 we can first name the result of the first three lines and run the last line separately only when that result is a success.

:::table +header
*
  * Environment and initial stack
  * Result of the first three lines
  * After the appended `add`
*
  * $`ρ_A`, $`[]`
  * $`\mathrm{ok}([S])`
  * $`\mathrm{error}(\mathrm{stackUnderflow}(2))`
*
  * $`ρ_D`, $`[]`
  * $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`
  * Returns the error of the first three lines unchanged
*
  * $`ρ_A`, $`[D]`
  * $`\mathrm{ok}([S,D])`
  * $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`
*
  * $`ρ_A`, $`[B]`
  * $`\mathrm{ok}([S,B])`
  * $`\mathrm{ok}([B+S])`
:::

In the first row the computation of the folded expression succeeds, but the continuation code gets only one of the two values it requires, from $`[S]`. In the second row the earlier addition fails, so no stack arises to pass to the continuation code. The error value of the third row is the same as that of the second row, but it arises at a different place. Because the environment is $`ρ_A`, the earlier addition succeeds, and the continuation code fails when it tries to add the left $`D` and the right $`S`. The result does not record the position of the instruction that raised the error, so to know which instruction raised each of the two errors we have to look into the run of the prefix as well. In the fourth row the lower $`B` also becomes an actual operand when the continuation code starts. The rows of that sum are $`[0, 1, 2], [3, 4, 5]`.

The table also shows where the phrase "the initial stack is preserved" belongs. When the first three lines of the folded code succeed, they leave one more value, $`S`, on top of $`s`. If we claimed that $`s` always remains whatever code is appended, the fourth row would be a counterexample. There $`s=[B]` was consumed as the left operand of the second addition. What the sequential execution theorem promises is that the code after the prefix starts on the stack that the prefix leaves. What it then takes from that stack is up to that code.

The empty instruction sequence and the empty stack are different inputs. For example, running the empty instruction sequence on $`[D,A]` gives $`\mathrm{ok}([D,A])`, and running `[transpose]` on the empty stack gives $`\mathrm{error}(\mathrm{stackUnderflow}(1))`. On the empty stack, `[add, push B]` never gets the chance to fill up the stack in its second line. The first instruction lacks the two entries it needs, so it fails at once with `stackUnderflow 2`. Looking ahead at later instructions and counting when the needed values would appear cannot explain this run. The place to check an instruction's condition is right before that instruction.

:::disclosure
Checking in Lean · The table and empty inputs

With `observeStack` we check the four rows of the table above, the hand translation of $`x+T(T(⟨B⟩))`, the examples of the empty instruction sequence and the empty stack, and the success of `shortCode` from the initial stack $`[B]` in Section 4.3. The sum in the fourth row of the table is written as its shape and rows.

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
#guard observeStack (run ρA [] [D, A]) == .ok [view D, view A]
#guard observeStack (run ρA [.transpose] []) == .error (.stackUnderflow 1)
#guard observeStack (run ρA [.add] []) == .error (.stackUnderflow 2)
#guard observeStack (run ρA [.add, .push B] []) == .error (.stackUnderflow 2)
#guard observeStack (run ρA shortCode [B]) == .ok [view S]
```
:::

This machine has only instructions that go on to the next line. Adding branches, jumps back, function calls or renaming would require deciding anew what to keep as state during a run and when to stop. Within the scope of this book, a fixed environment and finite instruction sequences are enough. In the next chapter, the three and five lines chosen by hand come back as cases of the translation of one expression. What we will newly prove is that for every expression the generated code either leaves one value on top of the original initial stack or ends with the first error of the source. Together with Theorem 6.3, that fact explains, when a transposition or an addition is appended to the generated code, what follows and where the run stops.

# Lean constructs introduced in this chapter
%%%
tag := "constructs-machine"
%%%

:::table +header
*
  * Kind
  * Construct
  * Use
*
  * Types and notation
  * `List`, `[]`, `::`, `++`
  * Finite lists, the empty list, adding a head, appending.
*
  * Patterns
  * Overlapping patterns
  * The first matching branch is chosen. `.add, _` comes after the pattern that reads two entries.
*
  * Computation
  * `>>=`
  * Passes a successful result to the next function and returns an error unchanged.
*
  * Function
  * `Except.mapError`
  * Changes only the cause of a failure.
*
  * Tactic
  * `induction … generalizing`
  * Lets the induction hypothesis be used with a new value for the given variable.
*
  * Theorem
  * `List.cons_append`
  * When the left list has a head, exposes that head as the head of the appended list.
:::

The problems that ask you to predict the stack right before an instruction, and the error, are in the [Exercises](chapter-06/index.html#ch06-exercises). The [Homework](chapter-06/index.html#ch06-homework) adds an instruction that multiplies the top matrix by an integer factor and asks which lines of Theorem 6.3 must be written again.

# Exercises
%%%
tag := "ch06-exercises"
number := false
%%%

For each question, write the stack right before the instruction on paper, then fill in the `sorry` of the starter file. Write stacks from the top. How to get the practice files and run the checker is explained at the start of the [exercises of Chapter 1](chapter-01/index.html#ch01-exercises). Run the commands below in `pilot/`.

## C06-OPERANDS · What is there right before `add`?
%%%
tag := "C06-OPERANDS"
%%%

Write on paper the stack right before `add` in three runs.

* (1a) Run `[load x, add]` on the empty stack. With `x = A`, one value is pushed.
* (1b) With `x = D`, which two values are on the stack right before the `add` of the folded code?
* (1c) Run the same folded code with `x = A`. Write the two values right before `add` and the top after the run.

For each error, write the number of entries it required or the two shapes it compared, in order. In Lean, prove the theorems `operands_short`, `operands_mismatch` and `operands_sum`, which state the results of the three runs.

```
cp -n exercises/06/C06-OPERANDS.lean MyC06Operands.lean
python3 check_exercise.py C06-OPERANDS MyC06Operands.lean
```

[Solution](chapter-06/index.html#sol-C06-OPERANDS)

:::disclosure
Hint · The pattern of the addition rule

Does the stack $`[A]` have the form $`b::a::s`? If not, which row of Definition 6.1 applies? When there are two values, the lower one is the first argument of `addMatrices`.
:::

:::disclosure
Hint · The Lean proofs

In all three equations the environment and the initial stack are fixed. `rfl` unfolds `run` and `step` all the way and compares the two sides.
:::

## C06-PREPARE · Preparation code and the instructions that follow
%%%
tag := "C06-PREPARE"
%%%

`prepare` consists of the first two instructions of the folded code. What remains when preparation finishes on the initial stack `[D]`? Append `combine` to compute the sum on that stack and then transpose it. Check also where the `D` that was there from the start ends up.

In Lean, prove `prepare_on_D` first. In `prepare_then_combine`, instead of recomputing the stack after preparation, split the run in two with Theorem 6.3 and then use the result you just proved.

```
cp -n exercises/06/C06-PREPARE.lean MyC06Prepare.lean
python3 check_exercise.py C06-PREPARE MyC06Prepare.lean
```

[Solution](chapter-06/index.html#sol-C06-PREPARE)

:::disclosure
Hint · Splitting the run

`rw [run_append]` turns `run ρA (prepare ++ combine) [D]` in the goal into `run ρA prepare [D] >>= run ρA combine`. Which equation can then replace the prefix?
:::

## C06-FAILURE · The same continuation code, two places of failure
%%%
tag := "C06-FAILURE"
%%%

Append `[add]` to the folded code and run it on the empty stack. In which of the two environments does the first `add` fail? For the other environment, write the stack on which the run succeeds up to the first `add`, and predict the error that the next `add` will raise.

In Lean, prove the two equations `failure_on_A` and `failure_on_D` using Theorem 6.3 or its corollary.

```
cp -n exercises/06/C06-FAILURE.lean MyC06Failure.lean
python3 check_exercise.py C06-FAILURE MyC06Failure.lean
```

[Solution](chapter-06/index.html#sol-C06-FAILURE)

:::disclosure
Hint · Which theorem to use

In the environment where the prefix succeeds, split with `run_append`, state the result of the prefix with `have` and rewrite with it. In the environment where the prefix fails, give `run_append_error` the error equation of the prefix, proved by `rfl`.
:::

# Homework
%%%
tag := "ch06-homework"
number := false
%%%

We add to the machine an instruction `scale a` that holds an integer `a`. As in the homework of Chapter 1, scalar multiplication keeps the numbers of rows and columns and multiplies the value at each coordinate by `a`. Here we extend only the machine. We do not use the extended expressions or evaluation rules of the earlier chapters.

The extended machine shared by the three homework problems is shown below. In `ScaleInstr`, `base i` wraps an instruction `i` of the main text, and `stepScale` executes it with the `step` of the main text. `scale a` multiplies the single matrix on top by `a`. `runScale` is Definition 6.2 with only the one-step function replaced by `stepScale`. The homework of Chapter 7 uses these definitions as they are.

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

## C06-SCALE · Scalar multiplication of one value
%%%
tag := "C06-SCALE"
%%%

First write the paper rules for `scale a` on the empty stack and on `m :: rest`. Write down the result of each rule. In the extended type, `base i` runs an existing instruction with the `step` of the main text. What happens in each rule when the factor is 0? Why can no zero matrix be made on the empty stack, and when the stack holds a value, what decides the size of the zero matrix?

In Lean, confirm the paper rules with `stepScale`. `scale_empty` and `scale_top` are the two rules, and `scale_zero_empty` and `scale_zero_top` are the cases with factor 0.

```
cp -n exercises/06/C06-SCALE.lean MyC06Scale.lean
python3 check_exercise.py C06-SCALE MyC06Scale.lean
```

[Solution](chapter-06/index.html#sol-C06-SCALE)

:::disclosure
Hint · The shape of a zero matrix

Whose numbers of rows and columns does `scaleMatrix 0 m` keep? On the empty stack, where could that matrix come from?
:::

## C06-APPEND · Proving Theorem 6.3 again
%%%
tag := "C06-APPEND"
%%%

`runScale` is Definition 6.2 with only the one-step function replaced by `stepScale`. Prove the same equation as Theorem 6.3. In the induction step, do not unfold `stepScale` to treat instructions one by one. Instead, say which expression's two results are enough to consider. For each of the two cases, write one sentence on how it handles the new instruction on the empty stack and on a nonempty stack.

In Lean, prove `runScale_append`.

```
cp -n exercises/06/C06-APPEND.lean MyC06Append.lean
python3 check_exercise.py C06-APPEND MyC06Append.lean
```

[Solution](chapter-06/index.html#sol-C06-APPEND)

:::disclosure
Hint · Comparing with the proof in the main text

In the proof of `run_append` in Section 4.5, what should `run` and `step` each be replaced by? What must be generalized so that the induction hypothesis can be used for every initial stack?
:::

## C06-POSITION · Where the preparing instruction goes
%%%
tag := "C06-POSITION"
%%%

What does `[load x, scale 0]` leave when the initial stack is `[]`? What happens if the two instructions are swapped? For the swapped order, explain the result by connecting the result of the first step with the error branch of the theorem.

In Lean, prove the two results of runs `position_load_first` and `position_scale_first`.

```
cp -n exercises/06/C06-POSITION.lean MyC06Position.lean
python3 check_exercise.py C06-POSITION MyC06Position.lean
```

[Solution](chapter-06/index.html#sol-C06-POSITION)

:::disclosure
Hint · The first step

In the swapped order, which stack does the first instruction `scale 0` receive? If that step is an error, what happens to the remaining instructions according to the definition of `runScale`?
:::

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

In $`ρ_A`, the first sum leaves $`[S]`, and the second `add` fails with a stack underflow. In $`ρ_D`, the shape error of the first `add` is the final result. No stack arises on which the second `add` could start. The first proof rewrites with the success equation `h` of the prefix and computes the one remaining `add`, and the second proof gives the corollary `run_append_error` the failure equation of the prefix.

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

```lean -show
end Chapter06
```
