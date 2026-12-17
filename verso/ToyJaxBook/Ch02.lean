import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Ch01

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Evaluation with First Errors" =>
%%%
tag := "ch02"
file := "chapter-02"
%%%

:::chapterGuide
*In this chapter.* Extend expressions with matrix addition, record the first error of a failing addition in the evaluator `eval`, and prove by structural induction that `eval` keeps the values of the expressions of Chapter 1.

*Prerequisites.* Chapter 1 matrices, shapes, transposition, and equality proofs with `rfl` and `rw`.

*Next.* Chapter 3 writes the same evaluation as eight rules and proves that the rules and `eval` give the same results.
:::

*Lean 4* · [ToyJaxBook.Core.Ch02](lean/Ch02.html) (errors and evaluation) · [All Lean sources](lean/index.html)

In Chapter 1, substituting $`x=A` into the double transpose $`T(T(x))` gave back $`A`. This time we put an addition in that place and form $`T(T(x+⟨B⟩))`. If $`B` has the same shape as $`A`, the inner sum can be computed. If we substitute the column vector $`D` for $`x`, so that both the rows and the columns disagree, what does the outer transpose receive? If the two sides of a larger expression fail with different errors, which one is the result of the whole expression?

```lean -show
namespace Chapter02

open Chapter01 (Matrix shape transpose transpose_twice sample column view)
open Chapter01 (scaleMatrix transpose_scale)
```

# Addition and shape checks by hand
%%%
tag := "addition-by-hand"
%%%

We add one node with two children to the expression trees of Definition 1.1. The literal $`⟨m⟩` and the variable $`x` are leaves, the transpose $`T(e)` has one child, and the addition $`l+r` has a left child $`l` and a right child $`r`. Parentheses are only notation for writing such a tree down. As in Chapter 1, an environment $`ρ` gives one matrix for every name, so reading $`x` always succeeds.

Let the running expression be $`E=T(T(x+⟨B⟩))`. The two rows of $`A` are $`[−2,−1,0]` and $`[1,2,3]`, and both rows of $`B` are $`[1,1,1]`. The environment $`ρ_A` gives $`A` to $`x` and $`D` to every other name. The environment $`ρ_D` gives $`D` to $`x` as well. The three rows of $`D` are $`[2]`, $`[1]` and $`[0]`. The value of $`⟨B⟩` is $`B` in every environment.

First compute the inner addition in $`ρ_A`. Both $`A` and $`B` are $`2×3`. The entry in the first row and second column has coordinate $`(0,1)`. There we add the entry $`−1` of $`A` and the entry $`1` of $`B` and get $`0`. In the second row and third column we get $`3+1=4`. The same calculation at all six positions gives $`S=[[−1,0,1],[2,3,4]]`.

:::table +header
*
  * Position in the expression
  * Shape
  * Value, rows listed from the top
*
  * $`x+⟨B⟩`
  * $`2×3`
  * $`[[−1,0,1],[2,3,4]]`
*
  * $`T(x+⟨B⟩)`
  * $`3×2`
  * $`[[−1,2],[0,3],[1,4]]`
*
  * $`T(T(x+⟨B⟩))`
  * $`2×3`
  * $`[[−1,0,1],[2,3,4]]`
:::

Transposition as in Definition 1.2 swaps rows and columns. The $`0` we just computed moves to $`(1,0)` under the first transpose and returns to $`(0,1)` under the second. Writing out all six entries again confirms that the second transpose gives back $`S`. We have used the same matrix law that let us remove a double transpose in Theorem 1.3, this time _after the sum has already been computed_.

In $`ρ_D` both leaves can be read, but the next step is stuck. The entry of $`D` in the second row and third column, at $`(1,2)`, does not exist. Nothing says what to add to the $`1` at the same position of $`B`. Conversely, the third row and first column of $`D`, at $`(2,0)`, holds $`0`, but $`B` has no third row. The fact that part of the sum can be computed, in the first column of the first two rows, does not determine the shape of the whole sum. Here we add two matrices only when the two inputs have _the same_ range of coordinates.

Equal row counts are not enough. For example, $`2×1` and $`2×3` let us choose a row index, but the second column on the right has no partner. Equal column counts are not enough either. $`3×3` and $`2×3` let us choose a column index, but the third row on the left has no partner. We check both conditions even when there are no entries. Listing the rows of $`0×3` and of $`0×0` gives the empty list in both cases, but after transposition one is 3×0 and the other is 0×0. Adding two 0×3 matrices succeeds with shape 0×3, while adding 0×3 and 0×0 fails because the columns differ. The shape of an expression has two axes, independent of the list of valid entry coordinates.

In general, when $`a` and $`b` have the same number of rows and the same number of columns, the shape of $`a+b` is their common shape and its entry at $`(i,j)` is $`a[i,j]+b[i,j]`. If either the rows or the columns disagree, the operation produces an error that records both shapes. We now need a way to write that error down as the result of the whole expression.

# Results and errors
%%%
tag := "results-and-errors"
%%%

We write the matrix $`S` obtained when $`E` finishes in $`ρ_A` as $`\mathrm{ok}(S)`, and the reason why $`E` could not be computed in $`ρ_D` as $`\mathrm{error}(\mathrm{mismatch}(3×1,2×3))`. Matrix values and errors together are called _results_ and written $`R`. In a general error $`\mathrm{mismatch}(p,q)`, $`p` is the shape of the left value and $`q` is the shape of the right value. Transposition applies only to a matrix that was obtained successfully, so the two shapes already recorded in an error do not change.

Recording the shapes in order distinguishes the errors of $`D+B` and $`B+D`. The first is $`(3×1,2×3)` and the second is $`(2×3,3×1)`. This is a separate fact from another one: when the sum exists, swapping the order of integer addition leaves the entries unchanged. To claim that an expression with its left and right sides swapped gives the same result in every environment, we must also check the failing cases.

Consider an expression with two inner additions. In $`ρ_A`, the $`x` of $`(x+y)+(T(x)+y)` is $`A` and $`y` is $`D`. On its own, the left addition fails with $`(2×3,3×1)`. On its own, the right addition fails with $`(3×2,3×1)`, because the value $`τ(A)` of $`T(x)` is $`3×2`. The outer addition never receives two matrices. The shape check alone cannot decide which of the two failures is the result of the whole expression.

This language evaluates the left side first. If the left side fails, its error is the result. Only after the left side has produced a matrix is the right side evaluated. If the right side also produces a matrix, the two shapes are compared. So the result of the expression above is $`\mathrm{error}(\mathrm{mismatch}(2×3,3×1))`, which comes from the left addition. In the inner addition of $`E` both sides are leaves, so both produce matrices, and the first failure happens at the last step, which compares the two shapes. The same phrase ‘addition error’ can mean passing on a child's error or checking two values and creating a new error.

# Matrix addition in Lean
%%%
tag := "addition-in-lean"
%%%

In Lean we reuse `Chapter01.Matrix` and `Chapter01.transpose` unchanged. Besides the three forms of Chapter 1, `Chapter02.Expr` has a constructor `add` that takes two expressions. `Chapter02.Env` is again a function from names to matrices. Bringing expressions that use only three constructors into these four-constructor expressions is the topic of §2.5.

```lean
inductive Expr where
  | lit (matrix : Matrix)
  | var (name : String)
  | trans (child : Expr)
  | add (left right : Expr)
```

```lean
abbrev Env := String → Matrix
```

The constructor `shapeMismatch` of `EvalError` takes two shapes, each made of two natural numbers. One `Nat × Nat` holds the rows and the columns in that order. The type of results is `Except EvalError Matrix`, which can hold either a success or an error. Just as Chapter 1 named the environment type, here we use `abbrev` to give the same type the short name `Result`. `.ok` and `.error` are the two constructors of `Except`. `deriving` asks Lean to build a printable representation of errors and a procedure that decides whether two errors are equal.

```lean
inductive EvalError where
  | shapeMismatch (left right : Nat × Nat)
  deriving Repr, DecidableEq
```

```lean
abbrev Result := Except EvalError Matrix
```

When we add two matrices of the same shape, the types of the coordinates must match too. A row index `i : Fin a.rows` of the left value carries the information that `i` is less than `a.rows`. The entry function on the right needs a `Fin b.rows`. Once we have the row equation `hr : a.rows = b.rows`, `Fin.cast hr i` changes the type of the range while keeping the natural-number part of the index. For the columns we use `hc` and `Fin.cast hc j`. This is why `sumMatrix`, which forms the sum at equal coordinates, takes two pieces of evidence.

```lean
def sumMatrix (a b : Matrix) (hr : a.rows = b.rows) (hc : a.cols = b.cols) : Matrix :=
  ⟨a.rows, a.cols, fun i j => a.entry i j + b.entry (Fin.cast hr i) (Fin.cast hc j)⟩
```

`addMatrices`, which actually computes the sum, checks the rows first and then the columns. Unlike an ordinary `if`, the success branch of `if hr : …` can use a named piece of evidence `hr` that the condition was true. Only where both checks are true can we use the two `Fin.cast` that we need.

```lean
def addMatrices (left right : Matrix) : Except EvalError Matrix :=
  if hr : left.rows = right.rows then
    if hc : left.cols = right.cols then
      .ok ⟨left.rows, left.cols, fun i j =>
        left.entry i j + right.entry (Fin.cast hr i) (Fin.cast hc j)⟩
    else .error (.shapeMismatch (shape left) (shape right))
  else .error (.shapeMismatch (shape left) (shape right))
```

`addMatrices_ok` is the equation for the case where the evidence for both checks is already known. Given only the equations to use, `simp only` unfolds `addMatrices` and selects the success branches of both `if` with `dite_eq_left`. The structure inside the result is the same as `sumMatrix` unfolded. If the rows differ, the error comes from the first check; if the rows agree but the columns differ, it comes from the second. `addMatrices_mismatch` states that the error is written the same way in both cases.

```lean
theorem addMatrices_ok (a b : Matrix) (hr : a.rows = b.rows) (hc : a.cols = b.cols) :
    addMatrices a b = .ok (sumMatrix a b hr hc) := by
  simp only [addMatrices, dite_eq_left hr, dite_eq_left hc, sumMatrix]
```

:::disclosure
Lean proof of `addMatrices_mismatch`

`by_cases hr` splits on whether the row counts are equal. If they are, the hypothesis `h` gives `hc`, which says that the columns differ, and `dite_eq_right` selects the failure branch of the second `if`. If the rows differ, we go straight to the failure branch of the first `if`.

```lean
theorem addMatrices_mismatch (a b : Matrix) (h : ¬ (a.rows = b.rows ∧ a.cols = b.cols)) :
    addMatrices a b = .error (.shapeMismatch (shape a) (shape b)) := by
  by_cases hr : a.rows = b.rows
  · have hc : a.cols ≠ b.cols := fun hc => h ⟨hr, hc⟩
    simp only [addMatrices, dite_eq_left hr, dite_eq_right hc]
  · simp only [addMatrices, dite_eq_right hr]
```
:::

# The evaluation function
%%%
tag := "eval-function"
%%%

The evaluation function `eval` computes the result by matching the outermost constructor of the expression against patterns. The recursive calls for transposition and addition always receive a child expression smaller than the input. Because it walks down a finite expression tree, it determines a result for every input without being given a separate number of steps.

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

In a `do` block, `let left ← eval ρ l` examines the result of `eval ρ l`. If it is `.ok left`, the matrix `left` is bound and evaluation continues with the next line; if it is `.error d`, the result of the whole block is `.error d`. `return` wraps a matrix obtained inside the block in `.ok`. The last line of the addition block, `addMatrices left right`, already returns an `Except` result, so it stays as it is. Wrapping it in a success again would put even a shape-check error inside a success.

The four equations below give names to the computation read off from each pattern of the evaluation function, so that we can reuse them. `bind` receives, as a function, the rest of the computation to run when the earlier result is a success. If the earlier result is an error, it returns that error without calling the function. The two `bind` in `eval_add` match the premises that the two propagation rules of Chapter 3 need. Chapters 4 and 7 use the same four equations.

```lean
theorem eval_lit (ρ : Env) (m : Matrix) : eval ρ (.lit m) = .ok m := rfl

theorem eval_var (ρ : Env) (x : String) : eval ρ (.var x) = .ok (ρ x) := rfl

theorem eval_trans (ρ : Env) (e : Expr) :
    eval ρ (.trans e) = (eval ρ e).bind (fun m => .ok (transpose m)) := rfl

theorem eval_add (ρ : Env) (l r : Expr) :
    eval ρ (.add l r) =
      (eval ρ l).bind fun a => (eval ρ r).bind fun b => addMatrices a b := rfl
```

Let us write the inputs of §2.1 in Lean. `A` and `D` are `sample` and `column` from Chapter 1, and `S` is the matrix obtained by supplying evidence that the two axes agree. Both environments give `D` to every name other than `"x"`. `inputs x y` is the environment that gives `x` to the name `"x"` and `y` to every other name.

```lean
def inputs (x y : Matrix) : Env :=
  fun name => if name == "x" then x else y
```

```lean
def A : Matrix := sample
def D : Matrix := column
def B : Matrix := ⟨2, 3, fun _ _ => 1⟩
def S : Matrix := sumMatrix A B rfl rfl

def ρA : Env := inputs A D
def ρD : Env := inputs D D

def sumExpr : Expr := .add (.var "x") (.lit B)
def bigE : Expr := .trans (.trans sumExpr)
```

Running the same inputs, we get the two results of `eval` by `rfl`, because the record after both transposes computes to the same value as `S`. `observe` shows a matrix as a value that holds its shape together with its list of entries, and shows an error unchanged. The two lines written with `#guard` compare observations with the expected numbers. Writing one row, or the shapes in the error, differently makes the check fail.

```lean
inductive Observation where
  | ok (value : (Nat × Nat) × List (List Int))
  | error (reason : EvalError)
  deriving Repr, DecidableEq

def observe (ρ : Env) (e : Expr) : Observation :=
  match eval ρ e with
  | .ok m => .ok (view m)
  | .error reason => .error reason
```

```lean
def dDB : EvalError := .shapeMismatch (3, 1) (2, 3)
```

```lean
example : eval ρA bigE = .ok S := rfl
example : eval ρD bigE = .error dDB := rfl

#guard observe ρA bigE == .ok ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard observe ρD bigE == .error (.shapeMismatch (3, 1) (2, 3))
```

:::disclosure
Checking the hand calculations of §2.1 in Lean

`view` checks the shapes and rows of the three inputs and of the sum `S`, and we also compare the $`3×2` value after the first transpose with the table. The two matrices `Z03` and `Z00` have no entries, and listing their rows gives the empty list for both; yet the sum of two 0×3 matrices succeeds, while the sum of 0×3 and 0×0 fails because the columns differ.

```lean
#guard view A == ((2, 3), [[-2, -1, 0], [1, 2, 3]])
#guard view B == ((2, 3), [[1, 1, 1], [1, 1, 1]])
#guard view D == ((3, 1), [[2], [1], [0]])
#guard view S == ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard observe ρA (.trans sumExpr) == .ok ((3, 2), [[-1, 2], [0, 3], [1, 4]])

def Z03 : Matrix := ⟨0, 3, fun i _ => i.elim0⟩
def Z00 : Matrix := ⟨0, 0, fun i _ => i.elim0⟩

#guard observe ρA (.add (.lit Z03) (.lit Z03)) == .ok ((0, 3), [])
#guard observe ρA (.add (.lit Z03) (.lit Z00)) == .error (.shapeMismatch (0, 3) (0, 0))
```
:::

# Are the expressions of Chapter 1 unchanged?
%%%
tag := "earlier-expressions"
%%%

In the previous chapter every variable of $`ρ` had a value and transposition always returned a matrix. After we switch to an evaluator that allows errors, what is the result when we read $`T(T(x))` again? `eval` should give the same matrix as in Chapter 1, only marked as a success. An expression that never meets an addition has no place to fail, and the computations for literals, variables and transposes produce the same matrices as the values of Chapter 1.

Let $`L_1` be the set of expressions built with the three constructors of Definition 1.1. The inclusion $`ι:L_1→\mathrm{Expr}` sends each of those three kinds of node to the same kind of node in the new expressions. Under a transpose it sends the child first. For example, $`ι(T(T(x)))` is $`T(T(x))` read as an expression of Chapter 2. In Lean the two types are distinct, so `embed` implements the inclusion directly.

```lean
def embed : Chapter01.Expr → Expr
  | .lit m => .lit m
  | .var x => .var x
  | .trans u => .trans (embed u)
```

The value function of Chapter 1 is `Chapter01.value`, and its result type is `Matrix`. The result type of `eval` is `Except EvalError Matrix`, so to compare the two functions we wrap the value of Chapter 1 in `.ok`.

*Theorem 2.1 (Values of earlier expressions).* For every environment $`ρ` and every expression $`u∈L_1` of Chapter 1, $`\mathrm{eval}\ ρ\ (ι(u))=\mathrm{ok}(v_ρ(u))`.

*Case literal.* $`ι(⟨m⟩)` is the literal that holds the same $`m`. By the evaluation equation for literals the result is $`\mathrm{ok}(m)`, and the value given by Definition 1.2 is $`m`, so the conclusion follows.

*Case variable.* $`ι(x)` reads the same name $`x`. The new evaluation function returns $`\mathrm{ok}(ρ(x))`, and the old value function returns $`ρ(x)`.

*Case transpose.* The induction hypothesis for the child $`u` is $`\mathrm{eval}\ ρ\ (ι(u))=\mathrm{ok}(v_ρ(u))`. We put this equation into the place of the child result in the evaluation equation for transposition. Since a successful matrix arrives, the result of the transpose is $`\mathrm{ok}(τ(v_ρ(u)))`. By Definition 1.2 this is $`\mathrm{ok}(v_ρ(T(u)))`. The transposed matrices are the same because the induction hypothesis provides _success_ and _the matrix value of Chapter 1_ at once.

In the three cases of the Lean proof, `value_lit`, `value_var` and `value_trans` are equations taken from the previous chapter. In the transpose case, unfolding `embed` lets `eval_trans` apply to the outer expression, and `ih` rewrites the inner computation to a success. At the end, the success branch of `Except.bind` matches the value of the transpose in Chapter 1.

```lean
theorem eval_embed (ρ : Env) (u : Chapter01.Expr) :
    eval ρ (embed u) = .ok (Chapter01.value ρ u) := by
  induction u with
  | lit m =>
    rw [Chapter01.value_lit]
    rfl
  | var x =>
    rw [Chapter01.value_var]
    rfl
  | trans u ih =>
    simp only [embed, eval_trans, ih, Chapter01.value_trans, Except.bind]
```

So applying Theorem 2.1 and then Theorem 1.3 to $`T(T(x))` in $`ρ_A` gives $`\mathrm{ok}(A)`. $`T(T(x+⟨B⟩))` contains the new addition, so this argument does not give the result of `eval`. That expression needs the success and failure derivations of §3.2.

# Right-first evaluation
%%%
tag := "right-first-evaluation"
%%%

A table of subexpression observations is easy on the eye, and it is tempting to read it in execution order. `results ρ e` lists the subexpressions starting from the root, and calls `observe` _separately_ for each expression in the list. The table below shows the observations of $`(x+y)+(T(x)+y)` in $`ρ_A`. A name that occurs twice is listed separately for each position in the tree.

:::table +header
*
  * Observed subexpression
  * Result of evaluating that expression alone
*
  * $`(x+y)+(T(x)+y)`
  * $`\mathrm{error}(\mathrm{mismatch}(2×3,3×1))`
*
  * $`x+y`
  * $`\mathrm{error}(\mathrm{mismatch}(2×3,3×1))`
*
  * $`x`, $`y` of the left sum
  * $`\mathrm{ok}(A)`, $`\mathrm{ok}(D)`, in that order
*
  * $`T(x)+y`
  * $`\mathrm{error}(\mathrm{mismatch}(3×2,3×1))`
*
  * $`T(x)`, the $`x` inside it, the $`y` of the right sum
  * $`\mathrm{ok}(τ(A))`, $`\mathrm{ok}(A)`, $`\mathrm{ok}(D)`, in that order
:::

The last rule of the derivation that passes the failure of the left sum on to the whole is _L-err_. Above it there is only the failing derivation of $`x+y`. The table contains more expressions than that. For example, the failure of the right sum is an observation obtained by giving that expression on its own. Below, `subexpressions` lists the subexpressions in that order, and the expression of the table is named `competing`. In Lean too we can check the whole list; note that its first and fifth elements are errors with different pairs of shapes.

```lean
def subexpressions (e : Expr) : List Expr :=
  e :: match e with
  | .lit _ | .var _ => []
  | .trans child => subexpressions child
  | .add l r => subexpressions l ++ subexpressions r

def results (ρ : Env) (e : Expr) : List Observation :=
  (subexpressions e).map (observe ρ)

def leftSum : Expr := .add (.var "x") (.var "y")
def rightSum : Expr := .add (.trans (.var "x")) (.var "y")
def competing : Expr := .add leftSum rightSum

#guard observe ρA leftSum == .error (.shapeMismatch (2, 3) (3, 1))
#guard observe ρA rightSum == .error (.shapeMismatch (3, 2) (3, 1))

#guard results ρA competing == [
  .error (.shapeMismatch (2, 3) (3, 1)),
  .error (.shapeMismatch (2, 3) (3, 1)),
  .ok ((2, 3), [[-2, -1, 0], [1, 2, 3]]),
  .ok ((3, 1), [[2], [1], [0]]),
  .error (.shapeMismatch (3, 2) (3, 1)),
  .ok ((3, 2), [[-2, 1], [-1, 2], [0, 3]]),
  .ok ((2, 3), [[-2, -1, 0], [1, 2, 3]]),
  .ok ((3, 1), [[2], [1], [0]])]
```

We could also define a language that evaluates the right side first. Then a failure on the right is passed on without a left premise, and reporting a failure on the left requires a right success. After both sides succeed, the pair of shapes is still in the order left value, right value. These two decisions are independent. Changing the evaluation order does not require swapping the left and right values of the addition.

```lean
def evalRight (ρ : Env) : Expr → Result
  | .lit m => .ok m
  | .var x => .ok (ρ x)
  | .trans e => do
    let m ← evalRight ρ e
    return transpose m
  | .add l r => do
    let b ← evalRight ρ r
    let a ← evalRight ρ l
    Chapter02.addMatrices a b
```

In the function above the right side is read first, into `b`, yet the last line is `addMatrices a b`. In $`ρ_A`, left-first evaluation gives $`(2×3,3×1)` and right-first evaluation gives $`(3×2,3×1)`. To prove `orders_differ`, `intro h` receives the assumption that the two results are equal, and `cases h` confirms that an equation between two different pairs of natural numbers has no possible case.

```lean
example : eval ρA competing = .error (.shapeMismatch (2, 3) (3, 1)) := rfl
example : evalRight ρA competing = .error (.shapeMismatch (3, 2) (3, 1)) := rfl

theorem orders_differ : eval ρA competing ≠ evalRight ρA competing := by
  intro h
  cases h
```

Given the same expression, the candidate `rightFirst` of Chapter 7 translates the right sum $`T(x)+y` first. Inside it, too, it pushes the right $`y` first and then $`T(x)`, so just before the first addition the stack holds $`τ(A),D` from the top down. The machine's `add` reads the top as the right value and the one below it as the left value, so it passes $`D` and $`τ(A)` in that order. That is why the error of this candidate is $`(3×1,3×2)`. `evalRight` evaluates the right $`y` first but still puts $`τ(A)` on the left with `addMatrices a b`, so it returns $`(3×2,3×1)`.

Let us look again at the $`E` of [C02-SWAP](chapter-02/index.html#C02-SWAP) in $`ρ_D`. `evalRight` reads the literal $`⟨B⟩` of the inner addition first and $`x` later. Both leaves succeed and $`D,B` are passed to `addMatrices` in that order, so the error pair of `evalRight` is $`(3×1,2×3)`. Left-first `eval` gives the same error. The effect of changing only the evaluation order shows up when two children produce different errors, as in the expression above.

Translating the same $`E` with `rightFirst` pushes $`B` onto the stack first and $`D` on top of it. `add` uses the $`D` it takes from the top as the right value, so the error pair of `rightFirst` is $`(2×3,3×1)`. Execution ends before it reaches the transpose instruction that follows. This error shows that a single addition is enough to reveal the swapped order of operands.

To observe the result of the other side after one child fails, we need a definition that exposes the state in the middle of evaluation. When Chapter 6 executes one instruction, it records the state before the next instruction as a stack.

# Lean constructs introduced in this chapter
%%%
tag := "constructs-errors"
%%%

:::table +header
*
  * Kind
  * Name
  * What it does in this chapter
*
  * Declaration
  * `deriving`
  * Asks Lean to generate printing and an equality test for errors.
*
  * Computation
  * `Except`, `do`, `←`, `return`, `bind`
  * Continues with a successful value and stops at an error.
*
  * Coordinates
  * `if` that names its evidence, `Fin.cast`
  * Obtains evidence that the row and column counts are equal and reads the same-numbered coordinate in two matrices.
*
  * Tactics
  * `rw … at …`, `simp only`, `intro`, `exact`
  * Rewrites a hypothesis with an equation or tidies a computation with the given equations; receives a premise or supplies evidence of the goal's type.
*
  * Checking
  * `#guard`
  * Compares the observation of a concrete expression with the predicted numbers.
:::

The exercises are in the [Exercises](chapter-02/index.html#ch02-exercises) section and the homework is in the [Homework](chapter-02/index.html#ch02-homework) section.

# Exercises
%%%
tag := "ch02-exercises"
number := false
%%%

First write down coordinates or derivation trees by hand, then fill in the blanks. For each result, tell apart the rule where an error first arises and the rules that pass on an error that already exists. To install Lean and to copy and check a starter file, follow the practice guide at the start of the [Chapter 1 Exercises](chapter-01/index.html#ch01-exercises).

## C02-PROBE · Why both rows and columns must be checked
%%%
tag := "C02-PROBE"
%%%

The left value is always `A`, which is 2×3. Build two matrices to put on the right. `rowOnly` has only the number of columns in common with it, and `colOnly` only the number of rows. Choose the entries freely. On paper, also write down how far the two values can be read at the same coordinates and from where on an entry has no partner.

In Lean, define the two matrices and prove `row_mismatch` and `col_mismatch`, which say that the observation of each addition is the given shape error.

```
cp -n exercises/02/C02-PROBE.lean MyC02Probe.lean
python3 check_exercise.py C02-PROBE MyC02Probe.lean
```

[Solution](chapter-02/index.html#sol-C02-PROBE)

:::disclosure
Hint · The error tells you the shape

The second pair of `.shapeMismatch` is the shape of the right value. Build a matrix of that shape; any entries will do. Both theorems are equations that computation confirms.
:::

## C02-SWAP · Right-first evaluation and swapped operands
%%%
tag := "C02-SWAP"
%%%

With the right-first evaluation `evalRight`, find the results of $`E` and $`⟨B⟩+x` in both environments. The second expression is `swapExpr`, which swaps the operands of `sumExpr`. Left-first `eval` produces the following error in $`ρ_D`.

```lean
def swapExpr : Expr := .add (.lit B) (.var "x")
#guard observe ρD swapExpr == .error (.shapeMismatch (2, 3) (3, 1))
```

Write down whether, in these two expressions, the ordered pair in the shape error also changes when only the child evaluated first changes. Compare with `competing` and explain in one sentence when an expression gives a different answer from left-first evaluation.

In Lean, fill in the four equations and the successful value `swapAnswer`.

```
cp -n exercises/02/C02-SWAP.lean MyC02Swap.lean
python3 check_exercise.py C02-SWAP MyC02Swap.lean
```

[Solution](chapter-02/index.html#sol-C02-SWAP)

:::disclosure
Hint · Closing the equations with `rfl`

All four equations are confirmed by computation. A new matrix that writes out the entries of `swapAnswer` may not compare by `rfl`. Recall what `addMatrices`, which `evalRight` calls last, builds, and how `S` was defined.
:::

# Homework
%%%
tag := "ch02-homework"
number := false
%%%

The `scaleMatrix a m` defined in the [Chapter 1 Homework](chapter-01/index.html#ch01-homework) keeps the shape and multiplies every entry by the integer `a`. This time we evaluate a language that can use addition and scalar multiples together. All homework problems use the shared definitions below. What is new is the last constructor `scale` of `SExpr` and the last equation of `seval`.

```lean
inductive SExpr where
  | lit (m : Matrix)
  | var (x : String)
  | trans (e : SExpr)
  | add (l r : SExpr)
  | scale (a : Int) (e : SExpr)

def seval (ρ : Env) : SExpr → Result
  | .lit m => .ok m
  | .var x => .ok (ρ x)
  | .trans e => do
    let m ← seval ρ e
    return transpose m
  | .add l r => do
    let a ← seval ρ l
    let b ← seval ρ r
    addMatrices a b
  | .scale a e => do
    let m ← seval ρ e
    return scaleMatrix a m

theorem seval_scale (ρ : Env) (a : Int) (e : SExpr) :
    seval ρ (.scale a e) = (seval ρ e).bind (fun m => .ok (scaleMatrix a m)) := rfl
```

## C02-SCALE · Transpose and scalar multiple
%%%
tag := "C02-SCALE"
%%%

The `transpose_scale` proved in the Chapter 1 Homework compares two matrices. Apply this law to expressions. Write down why the two expressions give the same result even when the child fails.

In Lean, prove `seval_trans_scale`.

```
cp -n exercises/02/C02-SCALE.lean MyC02Scale.lean
python3 check_exercise.py C02-SCALE MyC02Scale.lean
```

[Solution](chapter-02/index.html#sol-C02-SCALE)

:::disclosure
Hint · Split on the result of the child

Unfold the computations on both sides with `simp only [seval]`, then split on the result of `seval ρ e`. In the error branch both sides end with the same error. What matrix equation remains in the success branch?
:::

# Solutions
%%%
tag := "ch02-solutions"
number := false
%%%

## C02-PROBE
%%%
tag := "sol-C02-PROBE"
%%%

Adding one row, as in `rowOnly`, leaves the coordinates of the last row without a partner. Removing two columns, as in `colOnly`, leaves everything from the second column on without a partner. An addition that checks only rows misses `colOnly`, and one that checks only columns misses `rowOnly`. Any entries will do.

```lean -keep
def rowOnly : Matrix := ⟨3, 3, fun _ _ => 0⟩
def colOnly : Matrix := ⟨2, 1, fun _ _ => 0⟩

theorem row_mismatch :
    observe ρA (.add (.lit A) (.lit rowOnly)) =
      .error (.shapeMismatch (2, 3) (3, 3)) := rfl

theorem col_mismatch :
    observe ρA (.add (.lit A) (.lit colOnly)) =
      .error (.shapeMismatch (2, 3) (2, 1)) := rfl
```

## C02-SWAP
%%%
tag := "sol-C02-SWAP"
%%%

In these two expressions the leaves succeed whichever side is read first. The shapes of the same two values are compared in the original operand order, so the error pair does not change. In the successful environment the entries of the swapped sum differ from those of `S` only in the order of integer addition, so they are equal. When both children fail with different errors, the evaluation order shows in the result, as with `competing`. If `swapAnswer` is defined with `sumMatrix`, like `S`, or by an entry function that adds in the order `addMatrices` builds, the entry of `B` first, then `rfl` computes both sides to the same matrix. If the entry of `A` comes first, the two entry functions agree only by `Int.add_comm`, so `rfl` fails and the proof needs `funext` and `Int.add_comm`.

```lean -keep
theorem order_E_A : evalRight ρA bigE = .ok S := rfl

theorem order_E_D : evalRight ρD bigE = .error (.shapeMismatch (3, 1) (2, 3)) := rfl

def swapAnswer : Matrix := sumMatrix B A rfl rfl

theorem order_swap_A : evalRight ρA swapExpr = .ok swapAnswer := rfl

theorem order_swap_D :
    evalRight ρD swapExpr = .error (.shapeMismatch (2, 3) (3, 1)) := rfl
```

## C02-SCALE
%%%
tag := "sol-C02-SCALE"
%%%

If the child is an error, neither outer operation receives a matrix, so the two expressions give the same error. In the success case, unfolding the two success branches leaves the coordinate law `transpose_scale` of Chapter 1.

```lean -keep
theorem seval_trans_scale (ρ : Env) (a : Int) (e : SExpr) :
    seval ρ (.trans (.scale a e)) = seval ρ (.scale a (.trans e)) := by
  simp only [seval]
  cases seval ρ e with
  | ok m => simp only [bind, Except.bind, pure, Except.pure, transpose_scale]
  | error d => rfl
```

```lean -show
end Chapter02
```
