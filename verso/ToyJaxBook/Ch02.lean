import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Ch01

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Constructors, functions and errors" =>
%%%
tag := "ch02"
file := "chapter-02"
%%%

Chapter 1 computed with concrete matrices. You can prove facts about `transpose`, but a computation exists only as a Lean term applied to a known matrix, and nothing in it can fail. A compiler needs more: the program itself as data, inputs that arrive later, and an operation that can go wrong, such as adding two matrices of different shapes.

This chapter adds Toy JAX's source language. An `Expr` is a tree of literals, named inputs, transposes and additions, built from Chapter 1’s records and values. An `Env` supplies the input matrices, so you can store a program that transposes input x and adds a fixed matrix before knowing the value of x. `eval` follows the tree one constructor at a time and returns an `Except` result: a matrix, or a `shapeMismatch` error that records both operand shapes and passes through every parent node. Chapter 3 turns these constructor cases into proof cases.

*Goals.* By the end of this chapter you can do the following.

* Build an `Expr` and an `Env`, and predict what `eval` returns at each subexpression when a single input changes.
* Predict when `addMatrices` fails and which shape `shapeMismatch` records first, and design inputs that catch an addition that checks only one axis (C02-PROBE).
* Trace an error from a failed addition up through its parent transpose (C02-TRACE).
* Define a function by pattern matching on an `Except` value and prove its contract for every input with `constructor`, `intro` and `rfl` (C02-WORKSHOP).

```lean -show
namespace Chapter02

open Chapter01 (Matrix shape transpose view sample column)
```

# Distinguish values, expressions, and inputs
%%%
tag := "ch02-s1"
%%%

```lean
inductive Expr where
  | lit (matrix : Matrix)
  | var (name : String)
  | trans (child : Expr)
  | add (left right : Expr)

abbrev Env := String → Matrix

def inputs (x y : Matrix) : Env :=
  fun name => if name == "x" then x else y
```

A `Matrix` is the integer matrix from Chapter 1. A literal node holds a matrix directly, while an input node holds a name to look up. A transpose has one child expression. An addition has left and right children. An `Env` maps names to matrices. This chapter’s `inputs` supplies the first matrix for x and the second for any other name, including y.

# Add matching coordinates of matching shapes
%%%
tag := "ch02-s2"
%%%

```lean
inductive EvalError where
  | shapeMismatch (left right : Nat × Nat)
  deriving Repr, DecidableEq

def addMatrices (left right : Matrix) : Except EvalError Matrix :=
  if hr : left.rows = right.rows then
    if hc : left.cols = right.cols then
      .ok ⟨left.rows, left.cols, fun i j =>
        left.entry i j + right.entry (Fin.cast hr i) (Fin.cast hc j)⟩
    else .error (.shapeMismatch (shape left) (shape right))
  else .error (.shapeMismatch (shape left) (shape right))
```

At (i, j), the result is the integer sum of the two entries at (i, j). If either axis length differs, `shapeMismatch` records the left and right shapes in order. In `Except`, `.ok` denotes success and `.error` denotes failure. In the true branch, `if hr : …` provides evidence `hr` that the row counts are equal. `Fin.cast hr i` uses the same row number i as a valid index in the right matrix. Equal column counts justify the column index in the same way.

```lean
def eval (ρ : Env) : Expr → Except EvalError Matrix
  | .lit m => .ok m
  | .var name => .ok (ρ name)
  | .trans e => do
    let m ← eval ρ e
    return transpose m
  | .add l r => do
    let left ← eval ρ l
    let right ← eval ρ r
    addMatrices left right
```

`eval` returns literals directly and looks up input names. A transpose applies Chapter 1’s `transpose` to the child value. Addition evaluates the left child before the right. If a computation after `←` fails, that error is returned before the next line runs. Each recursive call uses a child of the current expression.

# Change just x in the environment
%%%
tag := "ch02-s3"
%%%

```lean
def workedTree : Expr := .add (.trans (.var "x")) (.lit ⟨3, 2, fun _ _ => 1⟩)

def firstEnv := inputs sample sample
def changedX := inputs column sample
```

`workedTree` contains x, its transpose, a fixed literal, and the addition at the root. What happens at these four positions when x changes from the 2×3 `sample` to the 3×1 `column`? For each environment, write the shape and entries or the error, in root, left transpose, its child x, and right literal order.

```lean
inductive Observation where
  | ok (value : (Nat × Nat) × List (List Int))
  | error (reason : EvalError)
  deriving Repr, DecidableEq

def observe (ρ : Env) (e : Expr) : Observation :=
  match eval ρ e with
  | .ok m => .ok (view m)
  | .error reason => .error reason

def subexpressions (e : Expr) : List Expr :=
  e :: match e with
  | .lit _ | .var _ => []
  | .trans child => subexpressions child
  | .add l r => subexpressions l ++ subexpressions r

def results (ρ : Env) (e : Expr) : List Observation :=
  (subexpressions e).map (observe ρ)
```

`observe` shows a successful matrix as a shape and rows of entries, and preserves errors. `results` evaluates each subexpression separately, listing the root, then the entire left branch, then the entire right branch. This order is for checking your table. In a single run, the root addition takes place after the child values have been obtained.

::::disclosure
Open after predicting · Run and check

```
lake build Chapter02
lake env lean Chapter02/Start.lean
```

```lean (name := runWorked)
#eval results firstEnv workedTree
#eval results changedX workedTree
```

```leanOutput runWorked
[Chapter02.Observation.ok ((3, 2), [[-1, 2], [0, 3], [1, 4]]),
 Chapter02.Observation.ok ((3, 2), [[-2, 1], [-1, 2], [0, 3]]),
 Chapter02.Observation.ok ((2, 3), [[-2, -1, 0], [1, 2, 3]]),
 Chapter02.Observation.ok ((3, 2), [[1, 1], [1, 1], [1, 1]])]
```

```leanOutput runWorked
[Chapter02.Observation.error (Chapter02.EvalError.shapeMismatch (1, 3) (3, 2)),
 Chapter02.Observation.ok ((1, 3), [[2, 1, 0]]),
 Chapter02.Observation.ok ((3, 1), [[2], [1], [0]]),
 Chapter02.Observation.ok ((3, 2), [[1, 1], [1, 1], [1, 1]])]
```

:::table +header
*
  * Position
  * Original
  * Only x changed
*
  * Root addition
  * 3×2, \[\[−1, 2\], \[0, 3\], \[1, 4\]\]
  * Shape mismatch (1×3, 3×2)
*
  * Left transpose
  * 3×2, \[\[−2, 1\], \[−1, 2\], \[0, 3\]\]
  * 1×3, \[\[2, 1, 0\]\]
*
  * Transpose child x
  * 2×3, \[\[−2, −1, 0\], \[1, 2, 3\]\]
  * 3×1, \[\[2\], \[1\], \[0\]\]
*
  * Right literal
  * 3×2, \[\[1, 1\], \[1, 1\], \[1, 1\]\]
  * Same shape and entries
:::

The right child is the same literal in both environments. The left transpose still succeeds in the second environment. The first error occurs at the root, when it tries to add the two child values.
::::

## C02-PROBE · Expose an addition that checks only one axis
%%%
tag := "C02-PROBE"
%%%

Start with `sample` for both inputs to `x + y`. Keep y fixed and design two replacements for x. In the first, change only the row count. In the second, change only the column count. On paper, mark which counterexample slips past a rows-only check and which slips past a columns-only check. Enter both inputs and actual evaluation predictions in your copy. The checker accepts any dimensions and entries that meet the constraints.

```
lake build Chapter02
cp -n exercises/02/C02-PROBE.lean MyC02Probe.lean
python3 check_exercise.py C02-PROBE MyC02Probe.lean
```

In PowerShell, replace each copy command with `Copy-Item source destination` and choose a fresh destination name. Read the first failure, edit the copy, and rerun the check for the exercise ID followed by `PASS`. [Solution](chapter-02/index.html#sol-C02-PROBE)

:::disclosure
Hint 1 · Write the fixed shape first

Write both axis lengths of the right-hand `sample`, and change just one position in each attempt.
:::

:::disclosure
Hint 2 · Read the arguments of the error

When `addMatrices` fails, check which operand’s shape is supplied first.
:::

## C02-TRACE · What does a transpose return when its child addition fails?
%%%
tag := "C02-TRACE"
%%%

Build `transpose (x + y)` in `practiceTree`. For A, use `inputs sample sample`. For B, use `inputs column sample`. Record the root, addition, x, and y observations, in that order, in `traceA` and `traceB`. Each observation is `.ok ((rows, cols), entriesByRow)` or `.error (.shapeMismatch leftShape rightShape)`.

```
lake build Chapter02
cp -n exercises/02/C02-TRACE.lean MyC02Trace.lean
python3 check_exercise.py C02-TRACE MyC02Trace.lean
```

[Solution](chapter-02/index.html#sol-C02-TRACE)

:::disclosure
Hint 1 · Distinguish the two parent nodes

A transpose has one child and an addition has two. Which one is the root of this tree?
:::

:::disclosure
Hint 2 · Compute from the leaves and record from the root

Find the values of x and y first. At the addition, compare shapes before adding, and check whether a value or an error reaches the transpose. List the results from the root down.
:::

## C02-WORKSHOP · Look up a parcel
%%%
tag := "C02-WORKSHOP"
%%%

A parcel lookup returns an Except value. Implement the two branches of route: pass a failed lookup through unchanged and add one stop to a successful count. Prove both contracts for arbitrary payloads.

Read `∀` as “for every” and `∧` as “and”. Replace `done` with the three lines below. The tactic `constructor` splits the goal in two. The bullet `·` focuses on the left goal, where `intro x` names an arbitrary input.

```
  constructor
  · intro x
    rfl
```

With the starter function, `rfl` fails on `route (Except.ok x) = Except.ok (x + 1)`. Repair the function and run the same three lines again. The left goal closes. On the right you will see `⊢ ∀ (msg : String), route (Except.error msg) = Except.error msg`. Finish this proof yourself.

```
cp -n exercises/02/C02-WORKSHOP.lean My02Workshop.lean
python3 check_exercise.py C02-WORKSHOP My02Workshop.lean
```

On the first check, read `unsolved goals` and the target to the right of `⊢`. [Solution](chapter-02/index.html#sol-C02-WORKSHOP)

:::disclosure
Hint 1 · Find the constructor with a payload

Which constructor carries a number?
:::

:::disclosure
Hint 2 · Split by constructor

Match on the lookup result. After choosing a constructor each contract computes.
:::

# Looking ahead
%%%
tag := "ch02-s4"
%%%

So far you check `eval` on one tree in one environment at a time, and a run says nothing about the inputs you did not try. Chapter 3 transforms trees. It rebuilds a transpose with one child and an addition with two, recursively, and proves by structural induction that the result returns the same matrix or the same error for every expression and every environment.

# Solutions
%%%
tag := "ch02-solutions"
number := false
%%%

## C02-PROBE
%%%
tag := "sol-C02-PROBE"
%%%

Replacing x with 4×3 slips past a check of column counts alone. Replacing it with 2×1 slips past a check of rows alone. Each error records the actual left shape and the unchanged right shape of 2×3.

```lean -keep
def rowMismatch : Matrix := ⟨4, 3, fun _ _ => 1⟩
def colMismatch : Matrix := ⟨2, 1, fun _ _ => 1⟩

def rowPrediction : Observation := .error (.shapeMismatch (4, 3) (2, 3))
def colPrediction : Observation := .error (.shapeMismatch (2, 1) (2, 3))
```

## C02-TRACE
%%%
tag := "sol-C02-TRACE"
%%%

In A, addition doubles each entry, then the outer node transposes the result. In B, the inner addition cannot add a 3×1 matrix to a 2×3 matrix. The outer transpose returns the same error. Evaluating y on its own gives the same value in both environments.

```lean -keep
def practiceTree : Expr := .trans (.add (.var "x") (.var "y"))

def traceA : List Observation :=
  [.ok ((3, 2), [[-4, 2], [-2, 4], [0, 6]]),
   .ok ((2, 3), [[-4, -2, 0], [2, 4, 6]]),
   .ok ((2, 3), [[-2, -1, 0], [1, 2, 3]]),
   .ok ((2, 3), [[-2, -1, 0], [1, 2, 3]])]

def traceB : List Observation :=
  [.error (.shapeMismatch (3, 1) (2, 3)),
   .error (.shapeMismatch (3, 1) (2, 3)),
   .ok ((3, 1), [[2], [1], [0]]),
   .ok ((2, 3), [[-2, -1, 0], [1, 2, 3]])]
```

## C02-WORKSHOP
%%%
tag := "sol-C02-WORKSHOP"
%%%

Once route computes on its input constructor, each branch closes by introducing an arbitrary input and reducing both sides. In the proof below, `<;>` applies the next tactic to every resulting goal.

```lean -keep
def route (lookup : Except String Nat) : Except String Nat :=
  match lookup with
  | .error reason => .error reason
  | .ok n => .ok (n + 1)

theorem parcelRoute : (∀ n, route (.ok n) = .ok (n + 1)) ∧
    (∀ msg, route (.error msg) = .error msg) := by
  constructor <;> intro x <;> rfl
```

```lean -show
end Chapter02
```
