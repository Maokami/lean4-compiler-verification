import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Ch01

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Evaluation with Errors and Left-to-Right Order" =>
%%%
tag := "ch02"
file := "chapter-02"
%%%

:::chapterGuide
*In this chapter.* Add matrix addition to expressions, decide by hand which error an expression reports, and prove by induction on expressions that the expressions of Chapter 1 keep their values.

*Prerequisites.* Chapters 0 and 1.

*Next.* Chapter 3 writes the same evaluation as rules and proves that the rules and the evaluator give the same results.
:::

*Lean 4* · [The Lean file of this chapter](lean/Ch02.html) · [All Lean sources](lean/index.html) · Module `Chapter02` · 5 exercises & homework (`C02-PROBE`–`C02-NOERR`)

:::keyTerms
Term :: Symbol / Lean :: Meaning :: First use
Result :: $`R`, `Result` :: `Except EvalError Matrix`: either `.ok m` or `.error d` :: §2.2, §2.4
Shape mismatch :: $`\mathrm{mismatch}(p, q)` :: Error `.shapeMismatch p q` recording left shape $`p` then right shape $`q` :: §2.1–2.2
First error :: `eval ρ e` :: The failure reported under strict left-to-right operand evaluation :: §2.2, §2.4
Structural induction :: `induction u with` :: Proof principle proving a property for leaves and preserving it across constructors :: §2.5
:::

An array compiler rejects an addition whose operand shapes do not match, and its message names the two shapes it found. A program may contain several such additions, yet a run stops at one of them and reports its error. An optimizer must not change which one.

*When an addition fails, which error is the result of the expression?*

If the value function of Chapter 1 is an idealized interpreter that never fails, the evaluator of this chapter is an idealized interpreter that can stop with an error. We add addition to the expressions, define results that are either a matrix or an error, and fix that the left side of an addition is evaluated first. We then write the evaluator `eval` in Lean and prove by structural induction that it gives the expressions of Chapter 1 their old values.

:::figureDiagram "ch02-left-first-error"
Left-first error short-circuiting on `competing = (x + y) + (T(x) + y)` in `ρ_A` versus right-first `evalRight`.
:::

:::table +header
*
  * Aspect
  * Total evaluation (`Chapter01.value`)
  * Left-first error evaluation (`Chapter02.eval`)
*
  * Return type
  * `Matrix` (every expression produces a matrix)
  * `Result = Except EvalError Matrix` (`.ok m` or `.error d`)
*
  * Addition `l + r`
  * Absent in Chapter 1
  * Evaluates `l` first; if `.ok a`, evaluates `r`; if `.ok b`, checks both shape axes
*
  * Commutativity of `l + r`
  * Would hold on matching shapes because `Int` addition commutes
  * Fails globally: `D + B` reports `mismatch(3×1, 2×3)` while `B + D` reports `mismatch(2×3, 3×1)`
*
  * Competing failures
  * Cannot arise
  * Leftmost failing addition in preorder wins (`(Except.error d).bind k = .error d`)
:::

```lean -show
namespace Chapter02

open Chapter01 (Matrix shape transpose transpose_twice sample column view)
open Chapter01 (scaleMatrix transpose_scale)
```

# Addition and shape checks by hand
%%%
tag := "addition-by-hand"
%%%

We add one node with two children to the expression trees of Definition 1.3. The literal $`⟨m⟩` and the variable $`x` are leaves, the transpose $`T(e)` has one child, and the addition $`l+r` has a left child $`l` and a right child $`r`. As in Chapter 1, an environment $`ρ` gives one matrix to every name, so reading $`x` always succeeds.

Let the running expression be $`E=T(T(x+⟨B⟩))`. The two rows of $`A` are $`[−2,−1,0]` and $`[1,2,3]`, and both rows of $`B` are $`[1,1,1]`. The environment $`ρ_A` gives $`A` to $`x` and $`D` to every other name. The environment $`ρ_D` gives $`D` to $`x` as well. The three rows of $`D` are $`[2]`, $`[1]` and $`[0]`.

First compute the inner addition in $`ρ_A`. Both $`A` and $`B` are $`2×3`, so we add at each of the six coordinates. At $`(0,1)` the entry $`−1` of $`A` and the entry $`1` of $`B` give $`0`. At $`(1,2)` we get $`3+1=4`. The six sums form $`S=[[−1,0,1],[2,3,4]]`, and the two transposes then act on $`S`.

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

The $`0` at $`(0,1)` moves to $`(1,0)` under the first transpose and returns under the second. This is Theorem 1.5 (a) applied to $`S`, a matrix computed by an addition.

In $`ρ_D` both leaves can be read, but the addition is stuck. $`D` has no entry at $`(1,2)` to add to the $`1` of $`B` there, and $`B` has no third row to match the $`0` of $`D` at $`(2,0)`. The first column of the first two rows could be added, but that does not determine the shape of the whole sum. We therefore add two matrices only when they have the same coordinates.

Equal row counts are not enough. In $`2×1` and $`2×3` every row index is shared, but the second and third columns on the right have no partner. Equal column counts are not enough either, as $`3×3` and $`2×3` show with the third row on the left. Both axes must agree.

*Definition 2.1 (Matrix addition and the shape check).* Let $`a` be $`r×c` and $`b` be $`r'×c'`. If $`r=r'` and $`c=c'`, the sum $`a+b` is the $`r×c` matrix with $`(a+b)[i,j]=a[i,j]+b[i,j]`. Otherwise the addition fails, and the failure records the two shapes $`r×c` and $`r'×c'`, the left one first.

The next section gives the failure a name and a place in the result of an expression.

# Results and errors
%%%
tag := "results-and-errors"
%%%

The matrix $`S` that $`E` produces in $`ρ_A` is written $`\mathrm{ok}(S)`. The reason why $`E` cannot be computed in $`ρ_D` is written $`\mathrm{error}(\mathrm{mismatch}(3×1,2×3))`.

*Definition 2.2 (Results and errors).* A *result* $`R` is either $`\mathrm{ok}(m)` for a matrix $`m` or $`\mathrm{error}(d)` for an error $`d`. The only error is $`\mathrm{mismatch}(p,q)`, where $`p` is the shape of the left value of an addition and $`q` the shape of the right value.

With results, the shape check of Definition 2.1 is a function: $`\mathrm{add}(a,b)` is $`\mathrm{ok}(a+b)` when the shapes are equal and $`\mathrm{error}(\mathrm{mismatch}(\mathrm{shape}(a),\mathrm{shape}(b)))` otherwise.

The order of the pair matters. The error of $`D+B` is $`\mathrm{mismatch}(3×1,2×3)` and that of $`B+D` is $`\mathrm{mismatch}(2×3,3×1)`. When the sum exists, swapping the two sides gives the same matrix, because integer addition is commutative. To claim that $`l+r` and $`r+l` always give the same result, we would also have to check the failing cases, and the two errors above already show that the claim is false.

Now consider an expression with two failing additions. In $`ρ_A`, take $`(x+y)+(T(x)+y)`, where $`x` is $`A` and $`y` is $`D`. On its own, the left addition fails with $`\mathrm{mismatch}(2×3,3×1)`. On its own, the right addition fails with $`\mathrm{mismatch}(3×2,3×1)`, because $`T(x)` has the $`3×2` value $`τ(A)`. The outer addition never receives two matrices. The shape check alone cannot decide which of the two failures is the result of the whole expression.

We decide it by an evaluation order: the left side of an addition is evaluated first. If the left side fails, its error is the result, and the right side is never evaluated. Only after the left side produces a matrix is the right side evaluated, and only after both produce matrices are their shapes compared. The result of the expression above is therefore $`\mathrm{error}(\mathrm{mismatch}(2×3,3×1))`, the error of the left addition.

A failing addition can thus do one of two things. It can pass on an error that one of its children produced, or it can compare two matrices and create a new error. In $`E` both children of the addition are leaves, so the error is created at the addition itself. The two transposes above it only pass it on. A transpose acts on matrices, so an error that has been recorded keeps its pair of shapes.

# Matrix addition in Lean
%%%
tag := "addition-in-lean"
%%%

In Lean we reuse `Chapter01.Matrix` and `Chapter01.transpose`. Besides the three forms of Chapter 1, `Expr` has a constructor `add` with two children. An environment is again a function from names to matrices.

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

Definition 2.2 becomes two declarations. The constructor `shapeMismatch` of `EvalError` takes two shapes, each a pair `Nat × Nat` of rows and columns. A result has the type `Except EvalError Matrix`, whose two constructors `.ok` and `.error` hold a matrix or an error; `Result` is a short name for it. The line `deriving Repr, DecidableEq` asks Lean to generate a way to print errors and a procedure that decides whether two errors are equal, which `==` then uses.

```lean
inductive EvalError where
  | shapeMismatch (left right : Nat × Nat)
  deriving Repr, DecidableEq
```

```lean
abbrev Result := Except EvalError Matrix
```

Adding at equal coordinates needs one more step in Lean. A row index of the left matrix has the type `Fin a.rows`, but the entry function of the right matrix expects a `Fin b.rows`. Given a proof `hr : a.rows = b.rows`, the function `Fin.cast hr` turns the first type into the second and keeps the number inside. So `sumMatrix`, the sum of Definition 2.1, takes the two equations as arguments.

```lean
def sumMatrix (a b : Matrix) (hr : a.rows = b.rows) (hc : a.cols = b.cols) : Matrix :=
  ⟨a.rows, a.cols, fun i j => a.entry i j + b.entry (Fin.cast hr i) (Fin.cast hc j)⟩
```

`addMatrices` performs the shape check of Definition 2.1. It obtains the two equations with a *dependent* `if`. In `if hr : c then t else e`, the branch `t` may use a proof `hr : c`, and the branch `e` a proof `hr : ¬c`. The rows are checked first, then the columns. Only in the branch where both checks succeed do we have the two proofs that `Fin.cast` needs.

```lean
def addMatrices (left right : Matrix) : Except EvalError Matrix :=
  if hr : left.rows = right.rows then
    if hc : left.cols = right.cols then
      .ok ⟨left.rows, left.cols, fun i j =>
        left.entry i j + right.entry (Fin.cast hr i) (Fin.cast hc j)⟩
    else .error (.shapeMismatch (shape left) (shape right))
  else .error (.shapeMismatch (shape left) (shape right))
```

Proofs about evaluation will not unfold `addMatrices` again. They use the two cases of the check, stated once.

*Lemma 2.3 (The two cases of addition).* (a) If $`a` and $`b` have equal rows and equal columns, $`\mathrm{add}(a,b)` is $`\mathrm{ok}` of their sum. (b) Otherwise it is $`\mathrm{error}(\mathrm{mismatch}(\mathrm{shape}(a),\mathrm{shape}(b)))`.

For (a), the lemma `dite_eq_left hr` says that a dependent `if` whose condition has the proof `hr` equals its first branch. `simp only` rewrites with it twice and unfolds `sumMatrix`, and the two sides become the same expression.

```lean
theorem addMatrices_ok (a b : Matrix) (hr : a.rows = b.rows) (hc : a.cols = b.cols) :
    addMatrices a b = .ok (sumMatrix a b hr hc) := by
  simp only [addMatrices, dite_eq_left hr, dite_eq_left hc, sumMatrix]
```

For (b), the failure can come from either check. `by_cases hr` splits on whether the rows are equal. If they are, the hypothesis `h` forces the columns to differ, and `dite_eq_right` selects the failure branch of the second `if`. If they are not, the first `if` already fails. Both branches build the same error, so the statement does not say which check failed.

```lean
theorem addMatrices_mismatch (a b : Matrix) (h : ¬ (a.rows = b.rows ∧ a.cols = b.cols)) :
    addMatrices a b = .error (.shapeMismatch (shape a) (shape b)) := by
  by_cases hr : a.rows = b.rows
  · have hc : a.cols ≠ b.cols := fun hc => h ⟨hr, hc⟩
    simp only [addMatrices, dite_eq_left hr, dite_eq_right hc]
  · simp only [addMatrices, dite_eq_right hr]
```

# The evaluator and its four equations
%%%
tag := "eval-function"
%%%

The evaluation order of §2.2 now becomes a definition, one equation for each kind of node.

*Definition 2.4 (Evaluation with first errors).* For an environment $`ρ`, the result $`\mathrm{eval}_ρ(e)` is defined by recursion on $`e`.

$$`\mathrm{eval}_ρ(⟨m⟩)=\mathrm{ok}(m),\qquad \mathrm{eval}_ρ(x)=\mathrm{ok}(ρ(x))`

For a transpose, if $`\mathrm{eval}_ρ(e)=\mathrm{ok}(m)` then $`\mathrm{eval}_ρ(T(e))=\mathrm{ok}(τ(m))`, and if $`\mathrm{eval}_ρ(e)=\mathrm{error}(d)` then $`\mathrm{eval}_ρ(T(e))=\mathrm{error}(d)`.

For an addition, (1) if $`\mathrm{eval}_ρ(l)=\mathrm{error}(d)`, the result is $`\mathrm{error}(d)`; (2) if $`\mathrm{eval}_ρ(l)=\mathrm{ok}(a)` and $`\mathrm{eval}_ρ(r)=\mathrm{error}(d)`, it is $`\mathrm{error}(d)`; (3) if both are $`\mathrm{ok}(a)` and $`\mathrm{ok}(b)`, it is $`\mathrm{add}(a,b)`.

Case (1) does not look at $`r`. This is where “left first” lives. Each equation refers only to the results of the children, so the recursion reaches the leaves of a finite tree and gives every expression exactly one result.

In Lean, `eval` matches the outermost constructor. The transpose and addition cases are written in a `do` block. A line `let m ← eval ρ e` looks at the result of `eval ρ e`. If it is `.ok m`, the block continues with the matrix `m`. If it is `.error d`, the whole block stops with `.error d`. `return` wraps a matrix in `.ok`.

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

The last line of the addition case has no `return`, because `addMatrices` already produces a result. Wrapping it in `.ok` again would not type-check, since it would put a result where a matrix is expected.

Proofs refer to the four lines through the equations below. The arrow `←` stands for `Except.bind`. `x.bind f` passes the matrix of a success `x` to `f`, and it returns an error `x` unchanged without calling `f`. All four equations hold by `rfl`. Chapters 3, 4 and 7 use them by name.

```lean
theorem eval_lit (ρ : Env) (m : Matrix) : eval ρ (.lit m) = .ok m := rfl

theorem eval_var (ρ : Env) (x : String) : eval ρ (.var x) = .ok (ρ x) := rfl

theorem eval_trans (ρ : Env) (e : Expr) :
    eval ρ (.trans e) = (eval ρ e).bind (fun m => .ok (transpose m)) := rfl

theorem eval_add (ρ : Env) (l r : Expr) :
    eval ρ (.add l r) =
      (eval ρ l).bind fun a => (eval ρ r).bind fun b => addMatrices a b := rfl
```

Now the inputs of §2.1. `A` and `D` are `sample` and `column` from Chapter 1. `inputs x y` gives `x` to the name `"x"` and `y` to every other name.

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

To compare results with numbers, `observe` shows a matrix as its shape and its list of rows, as `view` does, and keeps an error as it is.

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

The two results of $`E` hold by `rfl`. The two `#guard` lines state the same results as numbers, and the remaining lines check the inputs, the sum and the value after one transpose against the table of §2.1. Changing one entry or one shape makes a line fail.

```lean
example : eval ρA bigE = .ok S := rfl
example : eval ρD bigE = .error dDB := rfl

#guard observe ρA bigE == .ok ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard observe ρD bigE == .error (.shapeMismatch (3, 1) (2, 3))
```

```lean
#guard view A == ((2, 3), [[-2, -1, 0], [1, 2, 3]])
#guard view B == ((2, 3), [[1, 1, 1], [1, 1, 1]])
#guard view D == ((3, 1), [[2], [1], [0]])
#guard view S == ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard observe ρA (.trans sumExpr) == .ok ((3, 2), [[-1, 2], [0, 3], [1, 4]])
```

# Structural induction: the expressions of Chapter 1 are unchanged
%%%
tag := "earlier-expressions"
%%%

The new evaluator should not change the meaning of the old expressions. An expression without addition has no place to fail, so `eval` should give the value of Chapter 1, marked as a success.

Let $`L_1` be the set of expressions built with the three constructors of Definition 1.3. The inclusion $`ι:L_1→\mathrm{Expr}` sends each node to the node of the same kind, and the child of a transpose to its own image. In Lean the two expression types are distinct, so `embed` implements $`ι`.

```lean
def embed : Chapter01.Expr → Expr
  | .lit m => .lit m
  | .var x => .var x
  | .trans u => .trans (embed u)
```

:::annotatedFormula
$`\mathrm{eval}\ \rho\ (l + r) \;=\; (\mathrm{eval}\ \rho\ l).\mathrm{bind}\ \bigl(\lambda a \Rightarrow (\mathrm{eval}\ \rho\ r).\mathrm{bind}\ (\lambda b \Rightarrow \mathrm{addMatrices}\ a\ b)\bigr)`

*Outer bind (`(eval ρ l).bind ...`)*: runs the left child $`l` first; if it returns `.error d`, the whole addition immediately returns `.error d` without touching $`r`.

*Inner bind (`(eval ρ r).bind ...`)*: runs $`r` only when $`l` succeeded with matrix `a`, keeping `a` in scope while $`r` is evaluated.

*Ordered shape check (`addMatrices a b`)*: compares `a.rows = b.rows ∧ a.cols = b.cols` and records `(shape a, shape b)` — left operand first — on mismatch.
:::

*Proof strategy.* To connect `eval` on `embed u` back to `Chapter01.value ρ u` in Theorem 2.5, a single black-box matrix trick like Theorem 1.5 (b) is no longer enough: `embed` and `eval` traverse the entire tree `u` from root to leaves. We therefore use *structural induction* on `u : Chapter01.Expr`. Notice that the statement `eval ρ (embed u) = .ok (Chapter01.value ρ u)` bundles *two* facts into the induction hypothesis `ih`: (1) `embed u` does not fail, and (2) the matrix inside `.ok` equals `Chapter01.value ρ u`. Both halves are essential in the `.trans u` step so `(eval ρ (embed u)).bind ...` reduces across `.ok` to `.ok (transpose (Chapter01.value ρ u))`.

*Theorem 2.5 (Values of earlier expressions).* For every environment $`ρ` and every $`u∈L_1`, $`\mathrm{eval}_ρ(ι(u))=\mathrm{ok}(v_ρ(u))`.

Theorem 1.5 (b) needed no induction, because its proof used the value of $`e` only as one matrix. Here two different functions compute the two sides over the whole tree, so the proof must follow the tree down to its leaves. *Structural induction* proves a statement $`P(u)` for every $`u∈L_1` by proving it for each constructor. For the leaves $`⟨m⟩` and $`x` we prove $`P` directly. For $`T(u)` we may assume $`P(u)`, the *induction hypothesis*, and must prove $`P(T(u))`. Every tree is built from leaves by finitely many transposes, so the three cases reach every tree.

_Proof._ _Case $`⟨m⟩`._ $`ι(⟨m⟩)=⟨m⟩`, and Definition 2.4 gives $`\mathrm{ok}(m)`. Definition 1.4 gives the value $`m`.

_Case $`x`._ Both sides read the same name: $`\mathrm{ok}(ρ(x))` and $`ρ(x)`.

_Case $`T(u)`._ The induction hypothesis is $`\mathrm{eval}_ρ(ι(u))=\mathrm{ok}(v_ρ(u))`. Since $`ι(T(u))=T(ι(u))`, the transpose equation of Definition 2.4 receives the success $`\mathrm{ok}(v_ρ(u))`. With Definition 1.4 this gives

$$`\mathrm{eval}_ρ(ι(T(u)))=\mathrm{ok}(τ(v_ρ(u)))=\mathrm{ok}(v_ρ(T(u)))`

□

The hypothesis supplies two facts at once: the child succeeds, and its matrix is the value of Chapter 1. With only the first, we would know that the transpose succeeds but not with which matrix.

In Lean, `induction u with` produces one goal per constructor of `Chapter01.Expr`. In the case `trans u ih`, the name `ih` is the induction hypothesis for the child `u`. The proof is the paper proof with each step named.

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
    rw [embed, eval_trans, ih, Chapter01.value_trans]
    rfl
```

The table follows the goal of the case `trans` through the four rewrites. Lean writes `.trans u` as `u.trans`; the table shortens `Except.ok` to `.ok` and `Chapter01.value` to `value`.

:::table +header
*
  * Step
  * Goal
*
  * Start
  * `⊢ eval ρ (embed u.trans) = .ok (value ρ u.trans)`
*
  * `embed`
  * `⊢ eval ρ (embed u).trans = .ok (value ρ u.trans)`
*
  * `eval_trans`
  * `⊢ ((eval ρ (embed u)).bind fun m => .ok (transpose m)) = .ok (value ρ u.trans)`
*
  * `ih`
  * `⊢ ((.ok (value ρ u)).bind fun m => .ok (transpose m)) = .ok (value ρ u.trans)`
*
  * `value_trans`
  * `⊢ ((.ok (value ρ u)).bind fun m => .ok (transpose m)) = .ok (transpose (value ρ u))`
:::

The rewrite with `ih` is the step “the child succeeds with its old value”. After it, `bind` meets a success, and `rfl` computes both sides to the same result. For $`T(T(x))` in $`ρ_A`, Theorems 2.5 and 1.5 together give $`\mathrm{ok}(A)`. The expression $`E` contains an addition, so Theorem 2.5 says nothing about it. Theorem 2.5 also implies that an expression without addition never fails. The homework problem [C02-NOERR](chapter-02/index.html#C02-NOERR) extends this property to expressions with scalar multiplication.

# Going further
%%%
tag := "ch02-going-further"
%%%

The main line of the chapter is complete. This section collects three side topics: additions of matrices with no entries, observations of subexpressions taken one at a time, and an evaluator that reads the right side first.

## Additions of matrices with no entries
%%%
tag := "empty-additions"
%%%

The shape check looks at both axes even when there are no entries. The rows of $`Z_{0×3}` and of $`Z_{0×0}` from §1.8 both form the empty list. Yet adding two $`0×3` matrices succeeds with shape $`0×3`, while adding $`0×3` and $`0×0` fails because the columns differ.

```lean
def Z03 : Matrix := ⟨0, 3, fun i _ => i.elim0⟩
def Z00 : Matrix := ⟨0, 0, fun i _ => i.elim0⟩

#guard observe ρA (.add (.lit Z03) (.lit Z03)) == .ok ((0, 3), [])
#guard observe ρA (.add (.lit Z03) (.lit Z00)) == .error (.shapeMismatch (0, 3) (0, 0))
```

## Observing each subexpression on its own
%%%
tag := "subexpression-observations"
%%%

A table of all subexpressions with their results is easy to read, and it is tempting to read it as the course of the evaluation. `results ρ e` lists the subexpressions from the root, children left to right, and calls `observe` _separately_ for each. Here is `competing`, the expression $`(x+y)+(T(x)+y)` of §2.2, in $`ρ_A`.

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

The fifth entry is the error of the right addition. The evaluation of `competing` never computes it, because it stops at the left addition. An observation taken on its own shows what a subexpression would give, not what the evaluation of the whole expression did.

## Right-first evaluation
%%%
tag := "right-first-evaluation"
%%%

We could also define a language that evaluates the right side first. `evalRight` reads `r` into `b` before `l` into `a`, but its last line is still `addMatrices a b`. The evaluation order and the order of the pair in an error are two independent decisions.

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

On `competing` in $`ρ_A`, left-first evaluation reports $`\mathrm{mismatch}(2×3,3×1)` and right-first evaluation $`\mathrm{mismatch}(3×2,3×1)`. In the proof of `orders_differ`, `intro h` assumes that the two results are equal, and `cases h` finds that an equation between two different pairs of numbers has no case.

```lean
example : eval ρA competing = .error (.shapeMismatch (2, 3) (3, 1)) := rfl
example : evalRight ρA competing = .error (.shapeMismatch (3, 2) (3, 1)) := rfl

theorem orders_differ : eval ρA competing ≠ evalRight ρA competing := by
  intro h
  cases h
```

On $`E`, by contrast, both orders give $`\mathrm{mismatch}(3×1,2×3)` in $`ρ_D`, because both leaves of the addition succeed. The order shows only when two children fail with different errors. Chapter 7 meets the same distinction in a compiler that translates the right side first. There the machine's addition also swaps the two values, so even $`E` exposes it.

# Summary
%%%
tag := "ch02-summary"
number := false
%%%

The numbered definitions and theorems of this chapter:

:::table +header
*
  * Number
  * Statement
  * Lean name
*
  * Definition 2.1
  * Matrix addition with a check of both axes
  * `sumMatrix`, `addMatrices`
*
  * Definition 2.2
  * Results and errors
  * `EvalError`, `Result`
*
  * Lemma 2.3
  * The two cases of addition: equal shapes give the sum, other shapes the mismatch of both.
  * `addMatrices_ok`, `addMatrices_mismatch`
*
  * Definition 2.4
  * Evaluation with first errors, left side first
  * `eval` (`eval_lit`, `eval_var`, `eval_trans`, `eval_add`)
*
  * Theorem 2.5
  * An expression of Chapter 1 evaluates to the success of its old value.
  * `eval_embed`
:::

The Lean constructs used in this chapter, in the order of the sections:

:::table +header
*
  * Construct
  * What it does
*
  * `Except ε α`, `.ok`, `.error`
  * A value that is either a success holding an `α` or an error holding an `ε`.
*
  * `deriving Repr, DecidableEq`
  * Generate printing and a decision procedure for equality, used by `#eval` and `==`.
*
  * `Fin.cast h`
  * Turn a `Fin n` into a `Fin m` using `h : n = m`, keeping the number.
*
  * `if h : c then … else …`
  * An `if` whose branches receive a proof of `c` or of `¬c`.
*
  * `by_cases h : c`
  * Split a proof into the case `h : c` and the case `h : ¬c`.
*
  * `do`, `let x ← …`, `return`
  * Continue with the matrix of a success and stop at an error; `←` is `Except.bind`.
*
  * `induction u with`
  * Structural induction: one goal per constructor, with a hypothesis for each child.
:::

::::proofExercise "Board exercise — Tracing error creation versus error propagation"
Consider the expression $`F = T((x + \langle B \rangle) + (T(x) + \langle B \rangle))` in environment $`\rho_D` (where $`x \mapsto D` of shape $`3\times 1` and $`B` has shape $`2\times 3`). Determine (1) what `eval ρD F` returns, (2) what `evalRight ρD F` returns, and (3) which AST node *creates* the reported error in each run and which AST nodes merely *pass it on*.

1. Under left-first `eval`, the left child $`x + \langle B \rangle` of the outer addition runs first, compares $`D` ($`3\times 1`) with $`B` ($`2\times 3`), and *creates* `.error (.shapeMismatch (3, 1) (2, 3))`. The right child $`T(x) + \langle B \rangle` never runs; the outer addition and the outer $`T(\cdot)` merely *pass on* `.shapeMismatch (3, 1) (2, 3)`.
2. Under right-first `evalRight`, the right child $`T(x) + \langle B \rangle` runs first. Inside it, $`T(x)` succeeds with $`\tau(D)` of shape $`1\times 3`, and adding $`\tau(D)` to $`B` ($`2\times 3`) *creates* `.error (.shapeMismatch (1, 3) (2, 3))`. The outer addition and outer $`T(\cdot)` pass on `.shapeMismatch (1, 3) (2, 3)`.
3. Thus `eval ρD F ≠ evalRight ρD F`: the outer $`T(\cdot)` never flips shapes inside an already-created `EvalError`, whereas $`T(x)` inside the right child changes the matrix shape from $`3\times 1` to $`1\times 3` *before* the right mismatch is created.
::::

# Further reading
%%%
tag := "ch02-further"
number := false
%%%

* David Thrane Christiansen, _Functional Programming in Lean_, online edition tested with Lean 4.33.0, §4.3 [“Example: Arithmetic in Monads”](https://lean-lang.org/functional_programming_in_lean/Monads/Example___-Arithmetic-in-Monads/) (read 2026-12-17). An evaluator for integer expressions whose division may fail, first with `Option` and then with `Except`, written with the same `bind` as `eval`.
* Benjamin C. Pierce, _Types and Programming Languages_, MIT Press, 2002, chapter 3, §3.3 “Induction on Terms”. Structural induction on the terms of a small language, the principle behind the proof of Theorem 2.5.
* Jeremy Avigad, Leonardo de Moura, Soonho Kong and Sebastian Ullrich, _Theorem Proving in Lean 4_, online edition for Lean 4.33.0, §8.3 [“Structural Recursion and Induction”](https://lean-lang.org/theorem_proving_in_lean4/Induction-and-Recursion/#structural-recursion-and-induction) (read 2026-12-17). How Lean accepts a recursive definition such as `eval` and what `induction` produces.

# Exercises
%%%
tag := "ch02-exercises"
number := false
%%%

Each problem has a paper part and a Lean part, and you copy and check starter files as in the [Chapter 1 Exercises](chapter-01/index.html#ch01-exercises). For each error, tell apart the addition where it is created and the nodes that only pass it on.

## C02-PROBE · Why both rows and columns must be checked ★
%%%
tag := "C02-PROBE"
%%%

The left value is always `A`, which is 2×3. Build two matrices to put on the right. `rowOnly` has only the number of columns in common with it, and `colOnly` only the number of rows. Choose the entries freely. On paper, also write down how far the two values can be read at the same coordinates and from where on an entry has no partner.

In Lean, define the two matrices and prove `row_mismatch` and `col_mismatch`, which say that the observation of each addition is the given shape error.

```
cp -n exercises/02/C02-PROBE.lean MyC02Probe.lean
python3 check_exercise.py C02-PROBE MyC02Probe.lean
```

Hint: the second pair of `.shapeMismatch` is the shape of the right value. Build a matrix of that shape; any entries will do. Both theorems are equations that computation confirms.

[Solution ↓](chapter-02/index.html#sol-C02-PROBE)

## C02-LEFT · The first of two errors ★
%%%
tag := "C02-LEFT"
%%%

`twoErrors` is $`T(y+x)+(T(x)+y)` and `lateError` is $`(x+x)+(T(x)+y)`. In $`ρ_A`, each inner addition of `twoErrors` fails when evaluated on its own. In `lateError`, the left sum succeeds and only the right inner addition fails.

```lean
def twoErrors : Expr := .add (.trans (.add (.var "y") (.var "x"))) rightSum
def lateError : Expr := .add (.add (.var "x") (.var "x")) rightSum
```

On paper, evaluate each expression in $`ρ_A` left first. Write down which addition creates the reported error, which nodes only pass it on without a shape check, and which additions are never evaluated. In Lean, give the two errors as `firstError₁` and `firstError₂`, and prove `first₁` and `first₂`, which say that `eval` reports them.

```
cp -n exercises/02/C02-LEFT.lean MyC02Left.lean
python3 check_exercise.py C02-LEFT MyC02Left.lean
```

Hint: the left side of `twoErrors` fails inside a transpose. Does the transpose change the pair of shapes? In `lateError`, what does the left side produce?

[Solution ↓](chapter-02/index.html#sol-C02-LEFT)

## C02-SWAP · Right-first evaluation and swapped operands ★
%%%
tag := "C02-SWAP"
%%%

With the right-first evaluation `evalRight` of §2.6, find the results of $`E` and $`⟨B⟩+x` in both environments. The second expression is `swapExpr`, which swaps the operands of `sumExpr`. Left-first `eval` produces the following error in $`ρ_D`.

```lean
def swapExpr : Expr := .add (.lit B) (.var "x")
#guard observe ρD swapExpr == .error (.shapeMismatch (2, 3) (3, 1))
```

Write down whether, in these two expressions, the ordered pair in the shape error changes when only the child evaluated first changes. Compare with `competing` and explain in one sentence when an expression gives a different answer from left-first evaluation.

In Lean, fill in the four equations and the successful value `swapAnswer`.

```
cp -n exercises/02/C02-SWAP.lean MyC02Swap.lean
python3 check_exercise.py C02-SWAP MyC02Swap.lean
```

Hint: all four equations are confirmed by computation. A new matrix that writes out the entries of `swapAnswer` may not compare by `rfl`. Recall what `addMatrices`, which `evalRight` calls last, builds, and how `S` was defined.

[Solution ↓](chapter-02/index.html#sol-C02-SWAP)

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

## C02-SCALE · Transpose and scalar multiple ★★
%%%
tag := "C02-SCALE"
%%%

The `transpose_scale` proved in the Chapter 1 Homework compares two matrices. Apply this law to expressions. Write down why the two expressions give the same result even when the child fails.

In Lean, prove `seval_trans_scale`.

```
cp -n exercises/02/C02-SCALE.lean MyC02Scale.lean
python3 check_exercise.py C02-SCALE MyC02Scale.lean
```

Hint: unfold the computations on both sides with `simp only [seval]`, then split on the result of `seval ρ e`. In the error branch both sides end with the same error. What matrix equation remains in the success branch?

[Solution ↓](chapter-02/index.html#sol-C02-SCALE)

## C02-NOERR · Expressions without addition do not fail ★★★
%%%
tag := "C02-NOERR"
%%%

Only an addition creates an error. `SAddFree e` says that the extended expression `e` contains no addition.

```lean
def SAddFree : SExpr → Prop
  | .lit _ | .var _ => True
  | .trans e => SAddFree e
  | .add _ _ => False
  | .scale _ e => SAddFree e
```

On paper, prove by structural induction on $`e` that $`\mathrm{seval}_ρ(e)=\mathrm{ok}(m)` for some matrix $`m` whenever $`e` contains no addition. A leaf has no induction hypothesis. For a transpose or a scaling, say what the induction hypothesis gives and which matrix you choose. For an addition, the assumption is `False`, so no matrix is needed. In Lean, prove `seval_no_error`.

```
cp -n exercises/02/C02-NOERR.lean MyC02Noerr.lean
python3 check_exercise.py C02-NOERR MyC02Noerr.lean
```

Hint: begin with `induction e with`. In the case `trans e ih`, the hypothesis `h` is also a proof of `SAddFree e`, so `ih h` gives a matrix and an equation; take them apart with `obtain`. In the case `add`, `h` is a proof of `False`.

[Solution ↓](chapter-02/index.html#sol-C02-NOERR)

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

## C02-LEFT
%%%
tag := "sol-C02-LEFT"
%%%

In `twoErrors`, the left side $`T(y+x)` is evaluated first. Its addition compares $`D` and $`A` and creates $`\mathrm{mismatch}(3×1,2×3)`. The transpose above it passes the error on unchanged; it does not swap the pair, because it never receives a matrix. The outer addition then passes the error on without evaluating the right side, so the addition $`T(x)+y` is never evaluated.

In `lateError`, the left side $`x+x` succeeds with a $`2×3` matrix. The right side is evaluated next, and its addition compares $`τ(A)` and $`D` and creates $`\mathrm{mismatch}(3×2,3×1)`. The outer addition passes it on and never compares shapes itself.

```lean -keep
def firstError₁ : EvalError := .shapeMismatch (3, 1) (2, 3)
def firstError₂ : EvalError := .shapeMismatch (3, 2) (3, 1)

theorem first₁ : eval ρA twoErrors = .error firstError₁ := rfl

theorem first₂ : eval ρA lateError = .error firstError₂ := rfl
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

## C02-NOERR
%%%
tag := "sol-C02-NOERR"
%%%

A literal gives $`\mathrm{ok}(m)` and a variable $`\mathrm{ok}(ρ(x))`. For $`T(e)`, the hypothesis $`h` also says that $`e` has no addition, so the induction hypothesis gives $`\mathrm{seval}_ρ(e)=\mathrm{ok}(m)`, and $`T(e)` gives $`\mathrm{ok}(τ(m))`. The case $`a·e` is the same with $`a·m`. An addition contradicts $`h`, so that case needs no matrix. As in Theorem 2.5, the hypothesis must give both the success and its matrix: the matrix chosen for $`T(e)` is built from the matrix of $`e`.

```lean -keep
theorem seval_no_error (ρ : Env) (e : SExpr) (h : SAddFree e) :
    ∃ m, seval ρ e = .ok m := by
  induction e with
  | lit m => exact ⟨m, rfl⟩
  | var x => exact ⟨ρ x, rfl⟩
  | trans e ih =>
    obtain ⟨m, hm⟩ := ih h
    exact ⟨transpose m, by simp only [seval, hm]; rfl⟩
  | add l r => cases h
  | scale a e ih =>
    obtain ⟨m, hm⟩ := ih h
    exact ⟨scaleMatrix a m, by simp only [seval, hm]; rfl⟩
```

```lean -show
end Chapter02
```
