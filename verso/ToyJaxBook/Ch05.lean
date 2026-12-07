import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Ch01
import ToyJaxBook.Ch02

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Sequencing with Except" =>
%%%
tag := "ch05"
file := "chapter-05"
%%%

*Goals.* By the end of this chapter you can do the following.

* Draw the stack before each instruction and predict whether a run ends with a stack, with `stackUnderflow`, or with a shape mismatch whose first shape belongs to the left operand (C05-PROBE).
* Write instruction sequences that prepare operands on top of any starting stack and keep the values already there (C05-TRANSFER).
* Use `run_append` to explain which stack a suffix receives and why an error in the prefix is the error of the whole run (C05-TRANSFER).
* Prove a sequencing law like `run_append` by induction, generalizing the argument that changes between recursive calls (C05-WORKSHOP).

After Chapter 4, Toy JAX has a source language, an evaluator, and an optimizer proved to preserve the resulting matrix or shape error. All of it works on trees: the evaluator gets intermediate results by visiting the children of an expression and returning to their parent. A compiler's output is not a tree but a flat list of instructions, and nothing so far can express such a program or say what it does.

This chapter adds that second, target language. An `Instr` loads an input, pushes a literal, transposes or adds. `run` reads instructions from left to right, puts intermediate values on a `Stack` for later instructions to use, and stops at the first `VMError`: `stackUnderflow` when an instruction lacks operands, or `VMError.eval` wrapping Chapter 2’s `EvalError` when an addition fails. Its central law is `run_append`: running two joined sequences equals running the first and passing its stack to the second. You prove it by induction after generalizing the changing stack. Chapter 6 uses this law to explain the suffix of every compiled program.

```lean -show
namespace Chapter05

open Chapter01 (Matrix sample column transpose view)
open Chapter02 (Env EvalError addMatrices inputs)
```

# Do stacks of the same height give the same result?
%%%
tag := "ch05-s1"
%%%

The head of the list is the top of the stack. `load` looks up a name in the Chapter 2 environment and pushes its matrix. `push` puts the matrix literal carried by the instruction on the stack. `transpose` replaces the top matrix with its transpose. `add` takes the top matrix as the right operand and the one below it as the left operand. On success, it replaces the two with their sum. The matrices retain the shapes and entries from Chapter 1.

```lean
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

`sample` is the 2×3 matrix \[\[−2, −1, 0\], \[1, 2, 3\]\] and `column` is the 3×1 matrix \[\[2\], \[1\], \[0\]\]. Before running the three cases below, write down the height just before each `add` and predict the result. If the error gives two shapes, which operand's shape appears first?

```lean
def pairLoads : List Instr := [.load "x", .load "y"]
```

1. Start with an empty stack and run `[.load "x", .add]`. Set x to `sample`.
2. Start with an empty stack and run `pairLoads ++ [.add]`. Set x to `sample` and y to `column`.
3. In the second case, change only y to `sample`.

::::disclosure
Open after predicting · Stacks and results

```
lake build Chapter05
lake env lean Chapter05/Start.lean
```

1. At height 1, the VM returns `stackUnderflow 2`. The 2 is the number of operands required.
2. At height 2, the stack is \[y, x\] from the top down. `shapeMismatch (2, 3) (3, 1)` lists the shape of the left operand x and then that of the right operand y.
3. The height is still 2. Adding the two equal entries at each position leaves one 2×3 matrix on the stack, \[\[−4, −2, 0\], \[2, 4, 6\]\].
::::

# Reuse matrix operations in a single instruction
%%%
tag := "ch05-s2"
%%%

`step` checks how many operands are available by matching on the stack. If `right :: left :: rest` matches, `addMatrices left right` from Chapter 2 compares the row and column counts and adds the entries. The VM wraps its `EvalError` in `VMError.eval`, carrying both shapes through. Transposing an empty stack returns `stackUnderflow 1`. `observeStack` displays each matrix on a successful stack as its shape and a table of entries.

```lean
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

```lean
inductive Observation where
  | ok (stack : List ((Nat × Nat) × List (List Int)))
  | error (reason : VMError)
  deriving Repr, DecidableEq

def observeStack : Except VMError Stack → Observation
  | .ok stack => .ok (stack.map view)
  | .error reason => .error reason
```

Write the instruction sequence for `x + transpose (literal (transpose sample))` by hand. Load x first. Then push the literal from the right expression and transpose it. The VM now has both operands for the addition.

```lean
def literalSum : List Instr := [.load "x", .push (transpose sample), .transpose, .add]
```

The starting stack contains one `column`, and x is `sample`. Right after `push`, the top holds the 3×2 literal \[\[−2, 1\], \[−1, 2\], \[0, 3\]\]. Transposing it gives back the 2×3 `sample`. `add` consumes the two 2×3 matrices at the top. The final stack holds the sum \[\[−4, −2, 0\], \[2, 4, 6\]\], then the original column \[\[2\], \[1\], \[0\]\].

# Run the suffix on the prefix's result
%%%
tag := "ch05-s3"
%%%

`run` returns the supplied stack when the instruction list is empty. Otherwise, it uses `step` to get the stack for the remaining instructions. Here `let next ← ...` returns the first error it encounters. The next instruction runs when the current instruction succeeds and supplies a new stack.

```lean
def run (ρ : Env) : List Instr → Stack → Except VMError Stack
  | [], stack => .ok stack
  | instr :: code, stack => do
    let next ← step ρ instr stack
    run ρ code next
```

`run_append` says that running `first ++ second` has the same result as sequencing the execution of `second` after `first`. The `>>=` on the right passes the successful stack to the suffix and propagates any error. The proof uses induction on `first`. With an empty prefix, both sides run `second` on the starting stack. If the first instruction fails, both sides keep that error. If it succeeds, the induction hypothesis applies to the resulting stack `next`. `generalizing stack` makes the hypothesis available for this new stack.

```lean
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

If both x and y are `sample`, `pairLoads` passes two values to the suffix `[.add, .transpose]`. The final stack contains just the 3×2 matrix \[\[−4, 2\], \[−2, 4\], \[0, 6\]\]. If y is `column`, `pairLoads ++ [.add]` first raises `shapeMismatch (2, 3) (3, 1)`. Appending another `[.add]` leaves the observable error unchanged.

```lean (name := tryAppend)
#eval observeStack (run (inputs sample sample) (pairLoads ++ [.add, .transpose]) [])
#eval observeStack (run (inputs sample column) ((pairLoads ++ [.add]) ++ [.add]) [])
```

```leanOutput tryAppend
Chapter05.Observation.ok [((3, 2), [[-4, 2], [-2, 4], [0, 6]])]
```

```leanOutput tryAppend
Chapter05.Observation.error (Chapter05.VMError.eval (Chapter02.EvalError.shapeMismatch (2, 3) (3, 1)))
```

::::disclosure
Open after running · Results of the runs in Sections 1 and 2

The runs of the first two sections need `step` and `run`, which are defined only by this point, so they are listed here.

```lean (name := tryHeights)
#eval observeStack (run (inputs sample sample) [.load "x", .add] [])
#eval observeStack (run (inputs sample column) (pairLoads ++ [.add]) [])
#eval observeStack (run (inputs sample sample) (pairLoads ++ [.add]) [])
```

```leanOutput tryHeights
Chapter05.Observation.error (Chapter05.VMError.stackUnderflow 2)
```

```leanOutput tryHeights
Chapter05.Observation.error (Chapter05.VMError.eval (Chapter02.EvalError.shapeMismatch (2, 3) (3, 1)))
```

```leanOutput tryHeights
Chapter05.Observation.ok [((2, 3), [[-4, -2, 0], [2, 4, 6]])]
```

```lean (name := tryLiteral)
#eval observeStack (run (inputs sample column) literalSum [column])
```

```leanOutput tryLiteral
Chapter05.Observation.ok [((2, 3), [[-4, -2, 0], [2, 4, 6]]), ((3, 1), [[2], [1], [0]])]
```
::::

## C05-PROBE · Predict the height and shapes after transposing
%%%
tag := "C05-PROBE"
%%%

All three runs start with an empty stack. Draw each stack from the top down just before `add`, then fill in the three predictions in the starter file with the final stack or error. Write shapes as (rows, columns) and list successful stacks from the top down.

1. `shortPrediction` is the result of `[.load "y", .add]` with x set to `sample` and y set to `column`.
2. `mismatchPrediction` is the result of `[.load "y", .load "x", .transpose, .add]` in the same environment.
3. `repairedPrediction` uses the second sequence with just x changed to `transpose column`.

```
cp -n exercises/05/C05-PROBE.lean MyC05Probe.lean
python3 check_exercise.py C05-PROBE MyC05Probe.lean
```

[Solution](chapter-05/index.html#sol-C05-PROBE)

:::disclosure
Hint 1 · Count the height first

One load increases the height by one. Transpose replaces the top value. In each case, check whether add can take two values.
:::

:::disclosure
Hint 2 · Find the left operand

The first of the two loads supplies the left operand. Write down the shape that transpose produces.
:::

:::disclosure
Hint 3 · Draw the successful stack

Transpose `transpose column` once more and add each entry to the corresponding entry of y. Consume two operands and push one sum.
:::

## C05-TRANSFER · Prepare a stack for a suffix
%%%
tag := "C05-TRANSFER"
%%%

Write two instruction sequences. `prepare` sets up the two operands of `transpose x + literal column` on any starting stack. Addition takes place in `combine`, which replaces the two operands with their sum. Read x from the environment on every run and preserve the order and contents of every value already on the stack.

Let x be the new 1×3 matrix \[\[−1, 0, 1\]\] and start with `sample` on the stack. Draw the stack after `prepare` and the final stack after `prepare ++ combine ++ [.transpose]`. Then start from an empty stack and replace the final instruction with `.add`. Find the first error with x set to the new input and compare it with the first error when x is `sample`. Write and check your sequences in a copy of the starter before opening the hints or solution.

```
cp -n exercises/05/C05-TRANSFER.lean MyC05Transfer.lean
python3 check_exercise.py C05-TRANSFER MyC05Transfer.lean
```

Run all commands from `pilot/`. In PowerShell, use `Copy-Item source destination` with a fresh destination filename to copy a starter. [Solution](chapter-05/index.html#sol-C05-TRANSFER)

:::disclosure
Hint 1 · At the end of preparation

From the top down, you need the right operand, the left operand, and the starting stack.
:::

:::disclosure
Hint 2 · Where is the value to change?

Transpose acts only on the top. Transpose x while it is on top, and then push the literal.
:::

:::disclosure
Hint 3 · At the start of the suffix

If the prefix succeeds, it passes one sum above the starting stack to the suffix. Count how many values the appended add receives.
:::

## C05-WORKSHOP · Batch a ticket counter
%%%
tag := "C05-WORKSHOP"
%%%

```lean -show
namespace Workshop
```

```lean
def book : List Nat → Nat → Except String Nat
  | [], seats => .ok seats
  | n :: ns, seats => if n ≤ seats then book ns (seats - n) else .error "full"

abbrev BatchAppend :=
  ∀ (xs ys : List Nat) (seats : Nat),
    book (xs ++ ys) seats = (book xs seats >>= book ys)

example : book [2, 1] 4 = .ok 1 := rfl
example : book [2, 2] 3 = .error "full" := rfl
```

```lean -show
end Workshop

open Chapter05.Workshop (book)
```

Each group requests seats from a counter. A group that exceeds the remaining count fails. Keep the supplied definition of book. Edit only the proof of batch to show that processing two batches in order hands the remaining count to the second batch, propagating any first failure.

Try `induction xs` followed by `case nil => rfl`. In the remaining case the hypothesis mentions the current `seats`. Find the seat count the recursive call actually receives.

If you have a solution from an earlier version, copy the new starter to a fresh filename and transfer the proof after `:= by`. The definitions above come from `Chapter05.Workshop`.

```
cp -n exercises/05/C05-WORKSHOP.lean My05Workshop.lean
python3 check_exercise.py C05-WORKSHOP My05Workshop.lean
```

On the first check, read `unsolved goals` and the target to the right of `⊢`. [Solution](chapter-05/index.html#sol-C05-WORKSHOP)

:::disclosure
Hint 1 · Spot the changing argument

Which argument changes between recursive calls?
:::

:::disclosure
Hint 2 · Induct with seats general

Induct on the first batch with seats general. In the cons case split on whether the request fits.
:::

# Looking ahead
%%%
tag := "ch05-s4"
%%%

In this chapter, we wrote each sequence by hand, and nothing yet ties an instruction list to the expression it is meant to compute. Chapter 6 adds the compiler, which generates instructions from each expression constructor, and proves it correct for every expression. The theorem must hold for any starting stack and any suffix: a successful expression pushes one result onto the starting stack before the suffix runs, and a failed expression returns its first error. In the addition case of the proof, we will apply the left child’s induction hypothesis with the right child’s code still to run. Then we can apply the right child’s hypothesis with the left value on the stack. Finally the compiler theorem is composed with Chapter 4’s optimizer theorem.

# Solutions
%%%
tag := "ch05-solutions"
number := false
%%%

## C05-PROBE
%%%
tag := "sol-C05-PROBE"
%%%

The first run supplies a single column. In the second run, the right operand x has become 3×2 after transposing, and the left operand y is 3×1. In the third, x starts at 1×3 and becomes the same column as y. Double each entry of \[\[2\], \[1\], \[0\]\] to get the sum.

```lean -keep
def shortPrediction : Observation := .error (.stackUnderflow 2)
def mismatchPrediction : Observation := .error (.eval (.shapeMismatch (3, 1) (3, 2)))
def repairedPrediction : Observation := .ok [((3, 1), [[4], [2], [0]])]
```

## C05-TRANSFER
%%%
tag := "sol-C05-TRANSFER"
%%%

After preparation, the stack holds `column`, the transpose of x, then `sample`. The sum is the 3×1 matrix \[\[1\], \[1\], \[1\]\], so the suffix transposes it and leaves \[\[1, 1, 1\]\] above `sample`. When starting from an empty stack with a 1×3 input, the prefix succeeds and passes a single value to the final `add`. With a 2×3 input, the prefix's addition fails first with `shapeMismatch (3, 2) (3, 1)`. That is the error the caller sees when it runs the whole sequence.

```lean -keep
def prepare : List Instr := [.load "x", .transpose, .push column]
def combine : List Instr := [.add]
```

## C05-WORKSHOP
%%%
tag := "sol-C05-WORKSHOP"
%%%

Induction on the first batch with `seats` generalized lets the hypothesis apply to the remaining seat count. Each case then closes by unfolding `book` and splitting on whether the request fits.

```lean -keep
theorem batch (xs ys : List Nat) (seats : Nat) :
    book (xs ++ ys) seats = (book xs seats >>= book ys) := by
  induction xs generalizing seats with
  | nil => rfl
  | cons n ns ih =>
    by_cases h : n ≤ seats <;> simp [book, h, ih] <;> rfl
```

```lean -show
end Chapter05
```
