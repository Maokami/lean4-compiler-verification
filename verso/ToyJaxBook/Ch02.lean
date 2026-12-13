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
*In this chapter.* Extend expressions with matrix addition, define eight first-error evaluation rules as an inductive predicate, and prove they correspond to the recursive evaluator `eval`.

*Prerequisites.* Chapter 1 matrices, shapes, transposition, and equality proofs with `rfl` and `rw`.

*Next.* Chapter 3 defines semantic equivalence and proves that a double-transpose optimizer preserves both values and first errors.
:::

*Lean 4* · [ToyJaxBook.Core.Ch02](lean/Ch02.html) (errors and derivations) · [All Lean sources](lean/index.html)

In Chapter 1, substituting $`x=A` into the double transpose $`T(T(x))` gave back $`A`. This time we put an addition in that place and form $`T(T(x+⟨B⟩))`. If $`B` has the same shape as $`A`, the inner sum can be computed. If we substitute the column vector $`D` for $`x`, so that both the rows and the columns disagree, what does the outer transpose receive? If the two sides of a larger expression fail with different errors, which one is the result of the whole expression?

If the value function of Chapter 1 is an idealized calculator, the evaluation rules of this chapter are its receipt. The receipt records the matrix or error obtained when the calculation ends, and also which results of subexpressions were needed to obtain it. We read the receipt from the bottom up to check the result, and then prove that the evaluation function can always produce the same receipt. By the end of the chapter you can write the success or failure of an expression with addition as a derivation tree, translate the rules into an inductive predicate in Lean, and prove that they agree with the evaluation function.

```lean -show
namespace Chapter02

open Chapter01 (Matrix shape transpose transpose_twice sample column view)
open Chapter01 (scaleMatrix transpose_scale)
```

# Addition and shape checks by hand
%%%
tag := "ch02-s1"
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
tag := "ch02-s2"
%%%

We write the matrix $`S` obtained when $`E` finishes in $`ρ_A` as $`\mathrm{ok}(S)`, and the reason why $`E` could not be computed in $`ρ_D` as $`\mathrm{error}(\mathrm{mismatch}(3×1,2×3))`. Matrix values and errors together are called _results_ and written $`R`. In a general error $`\mathrm{mismatch}(p,q)`, $`p` is the shape of the left value and $`q` is the shape of the right value. Transposition applies only to a matrix that was obtained successfully, so the two shapes already recorded in an error do not change.

Recording the shapes in order distinguishes the errors of $`D+B` and $`B+D`. The first is $`(3×1,2×3)` and the second is $`(2×3,3×1)`. This is a separate fact from another one: when the sum exists, swapping the order of integer addition leaves the entries unchanged. To claim that an expression with its left and right sides swapped gives the same result in every environment, we must also check the failing cases.

Consider an expression with two inner additions. In $`ρ_A`, the $`x` of $`(x+y)+(T(x)+y)` is $`A` and $`y` is $`D`. On its own, the left addition fails with $`(2×3,3×1)`. On its own, the right addition fails with $`(3×2,3×1)`, because the value $`τ(A)` of $`T(x)` is $`3×2`. The outer addition never receives two matrices. The shape check alone cannot decide which of the two failures is the result of the whole expression.

This language evaluates the left side first. If the left side fails, its error is the result. Only after the left side has produced a matrix is the right side evaluated. If the right side also produces a matrix, the two shapes are compared. So the result of the expression above is $`\mathrm{error}(\mathrm{mismatch}(2×3,3×1))`, which comes from the left addition. In the inner addition of $`E` both sides are leaves, so both produce matrices, and the first failure happens at the last step, which compares the two shapes. The same phrase ‘addition error’ can mean passing on a child's error or checking two values and creating a new error.

We read the judgment $`ρ⊢e⇓R` as “evaluating the expression $`e` in the environment $`ρ` yields the result $`R`”. The right of $`⇓` can be a success or an error. The notation follows the evaluation judgment and the correspondence theorem of PL Chapter 1, and the big-step semantics in Section 9.3 of _The Hitchhiker’s Guide to Logical Verification_. A single judgment connects an expression with its final result. The computation needed in between appears as premises in the next section.

# Eight evaluation rules
%%%
tag := "ch02-s3"
%%%

Above the horizontal line we write the judgments that must be established first, or the conditions to check; below it, the judgment they give. If nothing is above the line, the conclusion can be written without any other evaluation judgment. A letter that occurs several times in one rule denotes the same thing each time. In particular, the environment $`ρ` of the premises appears unchanged in the conclusion.

*Definition 2.1 (First-error evaluation).* $`ρ⊢e⇓R` means that the judgment can be derived as a conclusion by finitely many uses of the following eight rules. $`τ` is the matrix transposition of Definition 1.2. In the addition rules, when two values $`a,b` have the same shape, $`\mathrm{sum}(a,b)` is the entrywise sum defined in §2.1. $`\mathrm{shape}(a)` is the shape of $`a`, its numbers of rows and columns in that order.

$$`\dfrac{}{ρ⊢⟨m⟩⇓\mathrm{ok}(m)}\;\textsf{Lit}\qquad \dfrac{}{ρ⊢x⇓\mathrm{ok}(ρ(x))}\;\textsf{Var}`

_Lit_ takes the matrix out of a literal. _Var_ reads a name in the environment. Because the environment gives a value for every name, neither rule has an error case. Names do not have fixed shapes. In two environments, the conclusion of _Var_ can give different matrices for the same $`x`.

$$`\dfrac{ρ⊢e⇓\mathrm{ok}(m)}{ρ⊢T(e)⇓\mathrm{ok}(τ(m))}\;\textsf{T-ok}\qquad \dfrac{ρ⊢e⇓\mathrm{error}(d)}{ρ⊢T(e)⇓\mathrm{error}(d)}\;\textsf{T-err}`

The $`m` above the line of _T-ok_ is the result of the child expression. Whether the child is a literal or a large addition, one premise saying that it produced a matrix is enough to transpose. In _T-err_ the same $`d` appears above and below the line. $`d` is the record of a shape check performed earlier. No rule lets a transpose write a new shape into an error.

$$`\dfrac{ρ⊢l⇓\mathrm{error}(d)}{ρ⊢l+r⇓\mathrm{error}(d)}\;\textsf{L-err}\qquad \dfrac{ρ⊢l⇓\mathrm{ok}(a)\quad ρ⊢r⇓\mathrm{error}(d)}{ρ⊢l+r⇓\mathrm{error}(d)}\;\textsf{R-err}`

To conclude with _L-err_, a single derivation of the left failure is enough. The right expression $`r` remains below the line, but there is no premise about it above. To conclude with _R-err_, we need both a derivation of the left success and a derivation of the right failure. The left value $`a` does not appear in the conclusion. Its only job is to fill the premise that the left side has no error that should already have ended evaluation.

$$`\dfrac{ρ⊢l⇓\mathrm{ok}(a)\quad ρ⊢r⇓\mathrm{ok}(b)\quad \mathrm{shape}(a)=\mathrm{shape}(b)}{ρ⊢l+r⇓\mathrm{ok}(\mathrm{sum}(a,b))}\;\textsf{A-ok}\qquad \dfrac{ρ⊢l⇓\mathrm{ok}(a)\quad ρ⊢r⇓\mathrm{ok}(b)\quad p=\mathrm{shape}(a), q=\mathrm{shape}(b)\quad p≠q}{ρ⊢l+r⇓\mathrm{error}(\mathrm{mismatch}(p,q))}\;\textsf{A-dim}`

_A-ok_ and _A-dim_ have two judgments that produce matrices and one shape condition. Equal shapes means that each of the two axes is equal. If both are equal, every coordinate fits the entrywise sum of _A-ok_. If either differs, _A-dim_ creates a new error. The first shape of the pair always comes from $`a`, and the second always from $`b`.

Given an expression to prove something about, look first at its outermost node. If a conclusion about $`T(e)` is needed, the candidates are the two transpose rules. Which of them applies becomes clear once a judgment about the child is established. For $`l+r`, first establish the judgment for the left child. If its result is an error, only the left failure rule is needed. If it is a success, examine the result of the right side as well. Only when the right side also succeeds do we check whether the shapes are equal and choose one of the last two rules. The rules can be used to climb up from a fixed conclusion to its justification, and also to go down from small expressions to large ones to find a result.

The order in which two premises are written above the line does not itself fix the evaluation order. On paper, reading the lower premise first gives the same rule. The decision that expresses left-first evaluation is that the right error rule requires _a left success_ while the left error rule has _no right premise_. If both propagation rules dropped the success condition on the other side, two failing children could lead to two different conclusions. In §2.6 we prove, as a theorem, that this cannot happen with the present rules.

# Two derivations of the same expression
%%%
tag := "ch02-s4"
%%%

In $`ρ_A` we first read $`x` to get $`A` and get $`B` from the literal. The two shapes $`2×3` are equal, so we can write the conclusion of _A-ok_. This conclusion becomes the premise of the first transpose, and the conclusion of the first transpose becomes the premise of the second. For the composition of the two transposes we use the matrix law of Theorem 1.3 to read $`τ(τ(S))` as $`S`.

$$`\dfrac{\dfrac{\dfrac{\dfrac{}{ρ_A⊢x⇓\mathrm{ok}(A)}\;\textsf{Var}\quad \dfrac{}{ρ_A⊢⟨B⟩⇓\mathrm{ok}(B)}\;\textsf{Lit}\quad 2×3=2×3}{ρ_A⊢x+⟨B⟩⇓\mathrm{ok}(S)}\;\textsf{A-ok}}{ρ_A⊢T(x+⟨B⟩)⇓\mathrm{ok}(τ(S))}\;\textsf{T-ok}}{ρ_A⊢E⇓\mathrm{ok}(τ(τ(S)))}\;\textsf{T-ok}`

The bottom judgment of this tree says in one line what was computed. The two leaves at the top remember where the entries came from. If someone asks why $`2` is in the second row and first column of $`S`, we climb up to _A-ok_ and find the $`1` of $`A` and the $`1` of $`B`. The fact that the two transposes restore that coordinate corresponds to the last two rules of the tree.

In $`ρ_D` the variable and the literal also both succeed. This time the $`3×1` of $`D` and the $`2×3` of $`B` differ. Write $`d=\mathrm{mismatch}(3×1,2×3)` for the error that first arises in _A-dim_. Each transpose around it gets a _T-err_.

$$`\dfrac{\dfrac{\dfrac{\dfrac{}{ρ_D⊢x⇓\mathrm{ok}(D)}\;\textsf{Var}\quad \dfrac{}{ρ_D⊢⟨B⟩⇓\mathrm{ok}(B)}\;\textsf{Lit}\quad 3×1≠2×3}{ρ_D⊢x+⟨B⟩⇓\mathrm{error}(d)}\;\textsf{A-dim}}{ρ_D⊢T(x+⟨B⟩)⇓\mathrm{error}(d)}\;\textsf{T-err}}{ρ_D⊢E⇓\mathrm{error}(d)}\;\textsf{T-err}`

After the last two rules, $`d` still contains the two shapes of the inner addition. The shape $`1×3` of $`T(D)` and the shape $`3×2` of $`T(B)` do not appear, because the transposes are not attached to each child of the addition but wait for the result of the addition. Even with two outer transposes in the failing derivation, the shape check still happens in only one place, at the addition.

Next put this failing expression on the left of an outer addition to form $`E+⟨A⟩`. In $`ρ_D`, attaching the derivation just above as the premise of _L-err_ finishes the job. The _Lit_ judgment for $`⟨A⟩` is true, but it is not part of that derivation. For $`⟨A⟩+E`, with the same $`E` on the right, we use _R-err_. Now we need both the judgment that the left literal was read and the judgment for the failing $`E`. Even when the two conclusions have the same error, the premises needed to reach them differ.

# The inductive predicate and the evaluation function in Lean
%%%
tag := "ch02-s5"
%%%

In Lean we reuse `Chapter01.Matrix` and `Chapter01.transpose` unchanged. Besides the three forms of Chapter 1, `Chapter02.Expr` has a constructor `add` that takes two expressions. `Chapter02.Env` is again a function from names to matrices. Bringing expressions that use only three constructors into these four-constructor expressions is the topic of §2.7. First we put side by side the two ways to find the result of an expression that may contain additions.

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

Rule _A-ok_ of Definition 2.1 used one equation between shapes, but in Lean that premise splits into two equations, one for the row counts and one for the column counts. The `¬ (… ∧ …)` of _A-dim_ says that the two equations cannot both be obtained. Reading it as requiring rows _and_ columns to differ would give a wrong rule for the inputs of §2.1 that differ in only one axis.

We translate Definition 2.1 into `Evaluates`. The type of `Evaluates ρ e R` is `Prop`. We use the same `inductive` as for a data type that stores computed values, but this time the constructors build evidence for evaluation judgments. For example, `transError` takes a derivation in which the child produced `.error d` and builds a derivation of the judgment that the transpose expression produces the same error. A predicate whose possible derivations are fixed by constructors in this way is called an _inductive predicate_.

```lean
inductive Evaluates (ρ : Env) : Expr → Result → Prop where
  | lit (m : Matrix) : Evaluates ρ (.lit m) (.ok m)
  | var (x : String) : Evaluates ρ (.var x) (.ok (ρ x))
  | transOk {e : Expr} {m : Matrix} :
      Evaluates ρ e (.ok m) → Evaluates ρ (.trans e) (.ok (transpose m))
  | transError {e : Expr} {d : EvalError} :
      Evaluates ρ e (.error d) → Evaluates ρ (.trans e) (.error d)
  | addLeftError {l : Expr} (r : Expr) {d : EvalError} :
      Evaluates ρ l (.error d) → Evaluates ρ (.add l r) (.error d)
  | addRightError {l r : Expr} {a : Matrix} {d : EvalError} :
      Evaluates ρ l (.ok a) → Evaluates ρ r (.error d) → Evaluates ρ (.add l r) (.error d)
  | addOk {l r : Expr} {a b : Matrix} :
      Evaluates ρ l (.ok a) → Evaluates ρ r (.ok b) →
      (hr : a.rows = b.rows) → (hc : a.cols = b.cols) →
      Evaluates ρ (.add l r) (.ok (sumMatrix a b hr hc))
  | addMismatch {l r : Expr} {a b : Matrix} :
      Evaluates ρ l (.ok a) → Evaluates ρ r (.ok b) →
      ¬ (a.rows = b.rows ∧ a.cols = b.cols) →
      Evaluates ρ (.add l r) (.error (.shapeMismatch (shape a) (shape b)))
```

In each constructor, what comes before the arrows are the premises of the rule on paper, and what follows the last arrow is the conclusion. _Lit_ and _Var_ became `lit` and `var`, and _T-ok_ and _T-err_ became `transOk` and `transError`. The addition rules _L-err_ and _R-err_ are `addLeftError` and `addRightError`. When both children succeed, _A-ok_ uses `addOk` and _A-dim_ uses `addMismatch`. For example, `addLeftError` has a place to write the right expression `r` but no place to pass a derivation for `r`. The constructor takes the expression as an argument because the conclusion it builds needs it. In contrast, `addRightError` has one more place, for the evidence that the left side became `.ok a`. Lean usually finds the arguments in curly braces from the premises or the goal. This is why, when the error `d` of the result is already written in the goal, we need not give the same error to the constructor again.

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

The four equations below give names to the computation read off from each pattern of the evaluation function, so that we can reuse them. `bind` receives, as a function, the rest of the computation to run when the earlier result is a success. If the earlier result is an error, it returns that error without calling the function. The two `bind` in `eval_add` match the premises that the two propagation rules need. Chapters 3 and 5 use the same four equations.

```lean
theorem eval_lit (ρ : Env) (m : Matrix) : eval ρ (.lit m) = .ok m := rfl

theorem eval_var (ρ : Env) (x : String) : eval ρ (.var x) = .ok (ρ x) := rfl

theorem eval_trans (ρ : Env) (e : Expr) :
    eval ρ (.trans e) = (eval ρ e).bind (fun m => .ok (transpose m)) := rfl

theorem eval_add (ρ : Env) (l r : Expr) :
    eval ρ (.add l r) =
      (eval ρ l).bind fun a => (eval ρ r).bind fun b => addMatrices a b := rfl
```

A function can be run on the entries of matrices, while an inductive predicate can point to the last rule used and to the derivations of its premises. For example, giving the function $`E` and $`ρ_D` produces the same shape error, but the result alone does not tell in which rule the error first arose. In the derivation, _A-dim_, which created the error, and _T-err_, which passed it on twice, are each one node. Conversely, the function lets us check large inputs without drawing derivation trees by hand.

Let us write the two derivations of §2.4 in Lean. `A` and `D` are `sample` and `column` from Chapter 1, and `S` is the matrix obtained by supplying evidence that the two axes agree. Both environments give `D` to every name other than `"x"`. `inputs x y` is the environment that gives `x` to the name `"x"` and `y` to every other name.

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

The inner sum of the successful derivation is built with `addOk`. The constructor needs a derivation for the variable, a derivation for the literal, and the equations for the two axes. The two `rfl` are evidence that on these inputs each axis computes to the same natural number on both sides. Then we use Theorem 1.3 to rewrite the result of the derivation obtained by transposing twice to `.ok S`.

```lean
theorem sum_ok : Evaluates ρA sumExpr (.ok S) :=
  .addOk (.var "x") (.lit B) rfl rfl

theorem example_ok : Evaluates ρA bigE (.ok S) := by
  have h := Evaluates.transOk (Evaluates.transOk sum_ok)
  rw [transpose_twice] at h
  exact h
```

`rw [transpose_twice] at h` changes the type of the hypothesis `h` instead of the current goal. It replaces `transpose (transpose S)`, which matches the left side of the theorem, with the right side `S`. `exact h` checks that the type of the derivation so obtained is the goal, and ends the proof.

In the middle of the failing derivation we put `addMismatch`. The row counts already differ, $`3` and $`2`, so the assumption that both the rows and the columns are equal fails at the first equation. `fun h => …` receives that assumption, and `cases h.1` confirms that no constructor can produce this equation between natural numbers. Adding two `transError` on top never changes the error of the result.

```lean
def dDB : EvalError := .shapeMismatch (3, 1) (2, 3)

theorem sum_error : Evaluates ρD sumExpr (.error dDB) :=
  .addMismatch (.var "x") (.lit B) (fun h => by cases h.1)

theorem example_error : Evaluates ρD bigE (.error dDB) :=
  .transError (.transError sum_error)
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

On two particular inputs, the derivation and the computation gave the same answer. Whether hand-drawn trees and the evaluator agree on every expression we now show with a general theorem.

# Correspondence between rules and computation
%%%
tag := "ch02-s6"
%%%

Suppose someone claims about the failing $`E` that transposition also flips the shapes inside an error. If we accepted that claim, the conclusions of the evaluation rules could differ even when the function gives the same result. Conversely, if we forgot the error rule for differing columns, then for some expressions on which the function produces an error we could not build any derivation. We must check separately whether we can go from derivations to computation and whether we can come back from computation to derivations.

*Theorem 2.2 (Correspondence of rules and computation).* For every environment $`ρ`, expression $`e` and result $`R`, $`ρ⊢e⇓R` holds if and only if $`\mathrm{eval}\ ρ\ e=R`.

## From derivations to computation
%%%
tag := "ch02-s6-derivation-to-eval"
%%%

A derivation is given, so we look at its last rule. We assume that this direction of the theorem can be applied to the smaller derivations above that rule. Once the computed result of each premise is known, we unfold the `eval` equation for the outer expression. Induction on the expression would make us find the last rule again in the transpose and addition cases, but induction on the derivation shows from the start which success or failure was given as a premise.

*Case Lit.* The derivation is $`ρ⊢⟨m⟩⇓\mathrm{ok}(m)`. `eval_lit` gives exactly that result for the literal. There are no premise derivations, so this case has no induction hypothesis.

*Case Var.* The result of the derivation is $`\mathrm{ok}(ρ(x))`. `eval_var` reads the same name in the same environment and wraps its value as a success. With the environments of Definition 1.1, evaluation never stops for lack of a value.

*Case T-ok.* The derivation of the premise gives the induction hypothesis $`\mathrm{eval}\ ρ\ e=\mathrm{ok}(m)`. When the child computation in the transpose equation is replaced by the right side of this equation, `bind` calls the function that transposes $`m`. The result $`\mathrm{ok}(τ(m))` is the conclusion of the last rule.

*Case T-err.* This time the induction hypothesis is $`\mathrm{eval}\ ρ\ e=\mathrm{error}(d)`. The transpose computation stops at that error, so the function that transposes a matrix is not called. The conclusion needs not a new error but exactly the $`\mathrm{error}(d)` of the premise.

*Case L-err.* The smaller derivation we are given is a single failure of the left side $`l`. By the induction hypothesis, $`\mathrm{eval}\ ρ\ l=\mathrm{error}(d)`. At the first `bind` of the addition equation this error becomes the whole result. The right computation never starts, so we do not need the right induction hypothesis either.

*Case R-err.* Let the induction hypothesis of the left derivation be $`\mathrm{ok}(a)` and that of the right derivation be $`\mathrm{error}(d)`. The first `bind` passes on $`a`, so the computation reaches the right side. The second `bind` stops at $`d`. No second value is obtained with which to call $`\mathrm{addMatrices}`.

*Case A-ok.* The two induction hypotheses give the computation equations saying that the left side produces $`a` and the right side $`b`. After the success branches of both `bind`, the remaining computation is $`\mathrm{addMatrices}\ a\ b`. Feeding the two axis equations received from the last rule to `addMatrices_ok` gives $`\mathrm{ok}(\mathrm{sum}(a,b))`.

*Case A-dim.* Here too the two induction hypotheses give two matrices, and the computation reaches $`\mathrm{addMatrices}\ a\ b`. By the condition of the last rule, the equations for the two axes do not both hold. If the rows differ, the first check fails. If the rows are equal, the columns must differ, so the second check fails. `addMatrices_mismatch` records the pair of shapes in the same order in both cases. Hence the error of the function equals the error of the derivation.

Note that in Lean the `h` of `induction h with` is a derivation, not an expression. One goal arises for each constructor that could have been used last, eight in all, and for each premise derivation the computation equation is given as an induction hypothesis. In the proof below, the `addLeftError` case has a single `ih`, and from `addRightError` on we see two, `ihL` and `ihR`.

```lean
theorem Evaluates.toEval {ρ : Env} {e : Expr} {R : Result} (h : Evaluates ρ e R) :
    eval ρ e = R := by
  induction h with
  | lit m => exact eval_lit ρ m
  | var x => exact eval_var ρ x
  | transOk _ ih =>
    rw [eval_trans, ih]
    rfl
  | transError _ ih =>
    rw [eval_trans, ih]
    rfl
  | addLeftError _ _ ih =>
    rw [eval_add, ih]
    rfl
  | addRightError _ _ ihL ihR =>
    rw [eval_add, ihL]
    simp only [Except.bind, ihR]
  | addOk _ _ hr hc ihL ihR =>
    rw [eval_add, ihL]
    simp only [Except.bind, ihR]
    exact addMatrices_ok _ _ hr hc
  | addMismatch _ _ hne ihL ihR =>
    rw [eval_add, ihL]
    simp only [Except.bind, ihR]
    exact addMatrices_mismatch _ _ hne
```

`rw` unfolds the computation equation for the root of the current expression and rewrites the earlier result with the induction hypothesis. The final `rfl` of the left error case checks that the computation stops at the error in `bind`. In the cases that reach the right side, `simp only [Except.bind, ihR]` rewrites the second computation. In the last two cases, where that computation succeeds, only the shape-check equation remains. Chapter 3 also splits on the last rule of a given derivation and obtains an induction hypothesis for each premise.

## From computation to derivations
%%%
tag := "ch02-s6-eval-to-derivation"
%%%

This time there is no derivation in hand. First we establish $`ρ⊢e⇓\mathrm{eval}\ ρ\ e` for an arbitrary expression $`e`. The starting point is an expression, so we use structural induction on the four constructors of expressions. For each child we assume a derivation that produces the child's computed result. Which result that is, we learn only after looking at the actual evaluation equation.

*Case literal.* The result computes to $`\mathrm{ok}(m)`. _Lit_ is exactly the derivation we need.

*Case variable.* The result computes to $`\mathrm{ok}(ρ(x))`. We build the derivation with _Var_.

*Case transpose.* If the computation of the child $`e` is $`\mathrm{ok}(m)`, we rewrite the computed result in the conclusion of the induction hypothesis to this success and obtain $`ρ⊢e⇓\mathrm{ok}(m)`. Adding _T-ok_ gives a derivation of the transposed matrix that the function returned. If the child computation is $`\mathrm{error}(d)`, the induction hypothesis gives a derivation of that failure, and we add _T-err_. In either branch the conclusion matches the computation of the parent.

*Case addition.* We first split on the left computation. If it fails, we state the left induction hypothesis for that failure and add _L-err_. This branch does not use the right induction hypothesis. If the left side is $`\mathrm{ok}(a)`, we keep its success derivation and split on the right computation. If the right side fails, the right induction hypothesis gives a derivation of that failure, and we add _R-err_. If the right side is $`\mathrm{ok}(b)` as well, we have derivations of both successes and compare the shapes. If both axes agree, the function returns the entrywise sum and _A-ok_ gives a derivation of that result. If either differs, the function returns an error that holds the pair of the left shape and the right shape, and _A-dim_ gives a derivation of that error.

Now if $`\mathrm{eval}\ ρ\ e=R` is given as a hypothesis, we use that equation to change the final result of the derivation just built to $`R`. The goal at this point is $`ρ⊢e⇓R`. During the induction there is no need to carry an arbitrary $`R` along for comparison; it is enough to build a derivation of the computed result first.

In Lean, `induction e with` creates a case for each of the four expression constructors. `cases h : eval ρ e with` splits on whether the result being computed is a success or an error, and leaves in each branch the equation `h` between the original computation and that result. That is why `rw [h] at ih` can adapt the result of the child derivation to the branch. In the addition case, `by_cases` splits on whether the proposition that joins the two axis equations with `∧` is true. In evidence that it is true, `.1` is the row equation and `.2` the column equation. Evidence that it is false goes directly into the premise of `addMismatch` that at least one of the two axes differs.

```lean
theorem eval_has_derivation (ρ : Env) (e : Expr) : Evaluates ρ e (eval ρ e) := by
  induction e with
  | lit m => exact .lit m
  | var x => exact .var x
  | trans e ih =>
    rw [eval_trans]
    cases h : eval ρ e with
    | ok m =>
      rw [h] at ih
      exact .transOk ih
    | error d =>
      rw [h] at ih
      exact .transError ih
  | add l r ihL ihR =>
    rw [eval_add]
    cases hl : eval ρ l with
    | error d =>
      rw [hl] at ihL
      exact .addLeftError r ihL
    | ok a =>
      rw [hl] at ihL
      simp only [Except.bind]
      cases hr : eval ρ r with
      | error d =>
        rw [hr] at ihR
        exact .addRightError ihL ihR
      | ok b =>
        rw [hr] at ihR
        simp only []
        by_cases h : a.rows = b.rows ∧ a.cols = b.cols
        · rw [addMatrices_ok a b h.1 h.2]
          exact .addOk ihL ihR h.1 h.2
        · rw [addMatrices_mismatch a b h]
          exact .addMismatch ihL ihR h
```

We combine the two directions as the two proofs of `↔`. The `h` that the right-hand proof `fun h => …` receives is the equation for the computed result. `h ▸ …` rewrites the result of a derivation, written as the left side of the equation, to the right side. In Lean, the “for every environment, expression and result” of Theorem 2.2 can be written `∀ ρ e R, Evaluates ρ e R ↔ eval ρ e = R`. In the theorem below, `ρ`, `e` and `R` are written as arguments after the name of the theorem.

```lean
theorem evaluates_iff {ρ : Env} {e : Expr} {R : Result} :
    Evaluates ρ e R ↔ eval ρ e = R := by
  exact ⟨Evaluates.toEval, fun h => h ▸ eval_has_derivation ρ e⟩
```

:::disclosure
Lean 4 formalization · `Chapter02.evaluates_iff`

The companion module `ToyJaxBook.Core.Ch02` proves the correspondence between `Evaluates` and `eval` in `evaluates_iff`. [View full proof](lean/Ch02.html#evaluates_iff).
:::

## Two corollaries
%%%
tag := "ch02-s6-corollaries"
%%%

*Determinism.* If both $`ρ⊢e⇓R_1` and $`ρ⊢e⇓R_2` have been derived for the same $`ρ,e`, we apply the forward direction of the theorem to both derivations. Reversing the first equation and chaining it with the second gives $`R_1=\mathrm{eval}\ ρ\ e=R_2`. If the result is a success, the two matrices must agree on both axes and in every entry; if it is an error, the two shapes must agree, including their order. What determinism says is that the result is unique.

*Totality.* For any $`ρ,e` we can choose a result. Taking $`R` to be $`\mathrm{eval}\ ρ\ e`, the second proof above built a derivation of exactly that result. This choice does not restrict $`R` to matrix successes. Totality applies to the failing $`E` as well, and in that environment the result that has a derivation is a shape error.

```lean
theorem evaluates_deterministic {ρ : Env} {e : Expr} {R₁ R₂ : Result}
    (h₁ : Evaluates ρ e R₁) (h₂ : Evaluates ρ e R₂) : R₁ = R₂ :=
  h₁.toEval.symm.trans h₂.toEval

theorem evaluates_total (ρ : Env) (e : Expr) : ∃ R, Evaluates ρ e R :=
  ⟨eval ρ e, eval_has_derivation ρ e⟩
```

`.symm` reverses the first computation equation, and `.trans` chains two equations with the same middle term. The `∃ R, …` of totality says that there is some $`R` for which a derivation exists. In Chapter 1 the notation `⟨…, …⟩` held the fields of a matrix structure. Here the goal is an existential proposition, so we build the evidence by giving first the result `eval ρ e` and then a derivation of that result. For instance, feeding `example_error` from the previous section into the forward direction shows that every derivation for $`E` in the same environment has that error as its result.

# Are the expressions of Chapter 1 unchanged?
%%%
tag := "ch02-s7"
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

*Theorem 2.3 (Values of earlier expressions).* For every environment $`ρ` and every expression $`u∈L_1` of Chapter 1, $`\mathrm{eval}\ ρ\ (ι(u))=\mathrm{ok}(v_ρ(u))`.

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

So applying Theorem 2.3 and then Theorem 1.3 to $`T(T(x))` in $`ρ_A` gives $`\mathrm{ok}(A)`. $`T(T(x+⟨B⟩))` contains the new addition, so this argument does not give the result of `eval`. That expression needs the success and failure derivations of §2.4.

# What a derivation lets us read
%%%
tag := "ch02-s8"
%%%

Suppose the result of a transpose expression is $`\mathrm{error}(d)`. To see why the shapes inside the error stayed as they are, read the bottom rule of the derivation backwards. The expression in the conclusion is a transpose, so the last rule is _T-ok_ or _T-err_. The conclusion is a failure, which rules out _T-ok_. Reading the premise of the remaining _T-err_, we can extract a derivation in which the child produced the same $`\mathrm{error}(d)`. For $`E`, using this method twice reaches the error derivation of the inner addition.

```lean
theorem trans_error_inv {ρ : Env} {e : Expr} {d : Chapter02.EvalError}
    (h : Evaluates ρ (.trans e) (.error d)) : Evaluates ρ e (.error d) := by
  cases h with
  | transError hChild => exact hChild
```

`cases h with` splits on the last constructor that built `h`. The type of the derivation already records `.trans e` and `.error d`, so constructors that do not fit that form do not appear as cases. Such a proof is called _inversion_. The induction of §2.6 applied a general theorem repeatedly to premise derivations; here inversion only needs to extract one premise from the last rule.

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

Right-first rules are also deterministic and total. The correspondence can be shown by changing the proof of Theorem 2.2 so that the error cases of addition look at the right side first. The shape check after both values are obtained and the proofs for the other expressions carry over unchanged. The correspondence proof for right-first rules is left as an exercise. Semantic equivalence in Chapter 3 and the correctness theorem in Chapter 5 take the left-first results fixed in this chapter as their reference.

Given the same expression, the candidate `rightFirst` of Chapter 5 translates the right sum $`T(x)+y` first. Inside it, too, it pushes the right $`y` first and then $`T(x)`, so just before the first addition the stack holds $`τ(A),D` from the top down. The machine's `add` reads the top as the right value and the one below it as the left value, so it passes $`D` and $`τ(A)` in that order. That is why the error of this candidate is $`(3×1,3×2)`. `evalRight` evaluates the right $`y` first but still puts $`τ(A)` on the left with `addMatrices a b`, so it returns $`(3×2,3×1)`.

Let us look again at the $`E` of [C02-SWAP](chapter-02/index.html#C02-SWAP) in $`ρ_D`. `evalRight` reads the literal $`⟨B⟩` of the inner addition first and $`x` later. Both leaves succeed and $`D,B` are passed to `addMatrices` in that order, so the error pair of `evalRight` is $`(3×1,2×3)`. Left-first `eval` gives the same error. The effect of changing only the evaluation order shows up when two children produce different errors, as in the expression above.

Translating the same $`E` with `rightFirst` pushes $`B` onto the stack first and $`D` on top of it. `add` uses the $`D` it takes from the top as the right value, so the error pair of `rightFirst` is $`(2×3,3×1)`. Execution ends before it reaches the transpose instruction that follows. This error shows that a single addition is enough to reveal the swapped order of operands.

To observe the result of the other side after one child fails, we need a definition that exposes the state in the middle of evaluation. When Chapter 4 executes one instruction, it records the state before the next instruction as a stack.

# Lean constructs introduced in this chapter
%%%
tag := "ch02-s9"
%%%

:::table +header
*
  * Kind
  * Name
  * What it does in this chapter
*
  * Declaration
  * `inductive` for an inductive predicate
  * One constructor per rule builds a derivation of the conclusion from derivations of the premises.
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
  * Logic
  * `∀`, `↔`, `▸`
  * States the correspondence for every expression in both directions, and rewrites the result of a derivation with an equation already obtained.
*
  * Logic
  * Conjunction `∧` and projections `.1`·`.2`
  * Expresses the equations for both axes together and extracts the row and column equations from the evidence.
*
  * Logic
  * `∃` and existence evidence `⟨…, …⟩`
  * Shows that some result exists by giving that result and a derivation. In Chapter 1 the same bracket notation held the fields of a matrix structure.
*
  * Equations
  * `.symm`·`.trans`
  * Reverses an equation, and chains two equations with the same middle term.
*
  * Tactics
  * `induction … with`, `cases … with` on a derivation
  * Induction on a derivation or an expression, and extraction of premises from the last rule of a derivation.
*
  * Tactics
  * `cases h : … with`, `by_cases`
  * Splits on the result of a computation and keeps the equation for that branch as `h`, or splits on whether a proposition is true.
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

## C02-TRACE · Reading another failing derivation
%%%
tag := "C02-TRACE"
%%%

`practiceTree` is $`T(x+y)`. The successful environment gives `A` to both names. First write down the entries and the shape of the inner sum, then write the list of entries after the transpose in `traceOkAnswer`. The failing environment gives `D` to $`x` and `A` to $`y`. Starting from the two leaves, draw the derivation tree of `trace_failure`. Then mark in that derivation the horizontal line where the error arises and the one where the error is passed on.

In Lean, fill in `traceOkAnswer` and prove `trace_ok` and `trace_failure`.

```
cp -n exercises/02/C02-TRACE.lean MyC02Trace.lean
python3 check_exercise.py C02-TRACE MyC02Trace.lean
```

[Solution](chapter-02/index.html#sol-C02-TRACE)

:::disclosure
Hint · Write the derivation from the bottom up

The goal of `trace_failure` is the failure of a transpose expression. Which constructor produces such a conclusion? Which addition rule has to supply the conclusion its premise needs? `example_error` in §2.5 is a derivation of the same form.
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

The `scaleMatrix a m` defined in the [Chapter 1 Homework](chapter-01/index.html#ch01-homework) keeps the shape and multiplies every entry by the integer `a`. This time we evaluate a language that can use addition and scalar multiples together. All homework problems use the shared definitions below. What is new is the last constructor `scale` of `SExpr`, the last equation of `seval`, and the two new rules of `SEvaluates`.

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

```lean
inductive SEvaluates (ρ : Env) : SExpr → Result → Prop where
  | lit (m : Matrix) : SEvaluates ρ (.lit m) (.ok m)
  | var (x : String) : SEvaluates ρ (.var x) (.ok (ρ x))
  | transOk {e : SExpr} {m : Matrix} :
      SEvaluates ρ e (.ok m) → SEvaluates ρ (.trans e) (.ok (transpose m))
  | transError {e : SExpr} {d : EvalError} :
      SEvaluates ρ e (.error d) → SEvaluates ρ (.trans e) (.error d)
  | addLeftError {l : SExpr} (r : SExpr) {d : EvalError} :
      SEvaluates ρ l (.error d) → SEvaluates ρ (.add l r) (.error d)
  | addRightError {l r : SExpr} {a : Matrix} {d : EvalError} :
      SEvaluates ρ l (.ok a) → SEvaluates ρ r (.error d) →
      SEvaluates ρ (.add l r) (.error d)
  | addOk {l r : SExpr} {a b : Matrix} :
      SEvaluates ρ l (.ok a) → SEvaluates ρ r (.ok b) →
      (hr : a.rows = b.rows) → (hc : a.cols = b.cols) →
      SEvaluates ρ (.add l r) (.ok (sumMatrix a b hr hc))
  | addMismatch {l r : SExpr} {a b : Matrix} :
      SEvaluates ρ l (.ok a) → SEvaluates ρ r (.ok b) →
      ¬ (a.rows = b.rows ∧ a.cols = b.cols) →
      SEvaluates ρ (.add l r) (.error (.shapeMismatch (shape a) (shape b)))
  | scaleOk (a : Int) {e : SExpr} {m : Matrix} :
      SEvaluates ρ e (.ok m) → SEvaluates ρ (.scale a e) (.ok (scaleMatrix a m))
  | scaleError (a : Int) {e : SExpr} {d : EvalError} :
      SEvaluates ρ e (.error d) → SEvaluates ρ (.scale a e) (.error d)
```

## C02-BRANCH · Adding cases to Theorem 2.2
%%%
tag := "C02-BRANCH"
%%%

First write the rules in two lines. Separate the case where the child succeeds from the case where it fails, write the inference rules on paper, and below them write one computation step with `do`. Then compare with `scaleOk`, `scaleError` and `seval_scale`. Check whether the child's derivation is still required when the factor is 0.

The earlier cases of both directions are given. In the forward direction, write down for each new rule the induction hypothesis obtained from the premise derivation, then compute `seval_scale` with that equation. In the backward direction, split into two cases according to the computed result of the child and adapt the child's induction hypothesis to each branch. In Lean, fill in the three `sorry`.

```
cp -n exercises/02/C02-BRANCH.lean MyC02Branch.lean
python3 check_exercise.py C02-BRANCH MyC02Branch.lean
```

[Solution](chapter-02/index.html#sol-C02-BRANCH)

:::disclosure
Hint · Follow the transpose case

A scalar multiple also takes one child and changes only a successful matrix. In both directions, start from the transpose case and replace `seval_trans` with `seval_scale` and the transpose rules with the scalar rules. The scalar rules take the factor `a` as an explicit argument.
:::

## C02-ZERO · Before multiplying by 0
%%%
tag := "C02-ZERO"
%%%

$`0·(x+⟨B⟩)` produces the 2×3 zero matrix in $`ρ_A`. Consider a candidate change that makes it return the same 2×3 zero matrix in every environment. Explain, naming the rules, why $`ρ_D` refutes that candidate.

In Lean, prove in turn the success in $`ρ_A` and its entries, the failing derivation in $`ρ_D`, and that the result differs from the constant zero matrix.

```
cp -n exercises/02/C02-ZERO.lean MyC02Zero.lean
python3 check_exercise.py C02-ZERO MyC02Zero.lean
```

[Solution](chapter-02/index.html#sol-C02-ZERO)

:::disclosure
Hint · The child comes before the factor

The last rule of `zero_error` does not look at the factor. Build the derivation of the child addition in the same way as `sum_error` in §2.5. In `zero_const_differs`, take the assumption that the two results are equal and split it with `cases`.
:::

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

## C02-TRACE
%%%
tag := "sol-C02-TRACE"
%%%

In the successful environment the two rows of the sum are $`[−4,−2,0]` and $`[2,4,6]`, and transposing gives the $`3×2` matrix $`[[−4,2],[−2,4],[0,6]]`. Call the failing environment $`ρ`. The two _Var_ that read $`ρ(x)` and $`ρ(y)` succeed. _A-dim_ (`addMismatch`) creates the error and _T-err_ (`transError`) passes the pair on unchanged.

$$`\dfrac{\dfrac{\dfrac{}{ρ⊢x⇓\mathrm{ok}(D)}\;\textsf{Var}\quad \dfrac{}{ρ⊢y⇓\mathrm{ok}(A)}\;\textsf{Var}\quad 3×1≠2×3}{ρ⊢x+y⇓\mathrm{error}(\mathrm{mismatch}(3×1,2×3))}\;\textsf{A-dim}}{ρ⊢T(x+y)⇓\mathrm{error}(\mathrm{mismatch}(3×1,2×3))}\;\textsf{T-err}`

```lean -keep
def practiceTree : Expr := .trans (.add (.var "x") (.var "y"))

def traceOkAnswer : Observation := .ok ((3, 2), [[-4, 2], [-2, 4], [0, 6]])

theorem trace_ok :
    observe (inputs A A) practiceTree = traceOkAnswer := rfl

theorem trace_failure :
    Evaluates (inputs D A) practiceTree (.error (.shapeMismatch (3, 1) (2, 3))) :=
  .transError (.addMismatch (.var "x") (.var "y") (fun h => by cases h.1))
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

## C02-BRANCH
%%%
tag := "sol-C02-BRANCH"
%%%

The two rules are as follows. The success rule takes a derivation of $`\mathrm{ok}(m)` for the child and gives $`\mathrm{ok}(a·m)`. The failure rule takes a derivation of $`\mathrm{error}(d)` for the child and gives the same $`\mathrm{error}(d)`. The computation step receives the child's matrix `m` in `do` and writes `return scaleMatrix a m` on the next line. Even when the factor is 0, both rules require a derivation of the child as a premise.

$$`\dfrac{ρ⊢e⇓\mathrm{ok}(m)}{ρ⊢a·e⇓\mathrm{ok}(a·m)}\;\textsf{S-ok}\qquad \dfrac{ρ⊢e⇓\mathrm{error}(d)}{ρ⊢a·e⇓\mathrm{error}(d)}\;\textsf{S-err}`

In the forward direction the induction hypothesis rewrites the child computation into an equation for a success or an error. Backwards, we first look at the result of that computation and then choose which rule to use.

```lean -keep
theorem seval_trans (ρ : Env) (e : SExpr) :
    seval ρ (.trans e) = (seval ρ e).bind (fun m => .ok (transpose m)) := rfl

theorem seval_add (ρ : Env) (l r : SExpr) :
    seval ρ (.add l r) =
      (seval ρ l).bind fun a => (seval ρ r).bind fun b => addMatrices a b := rfl

theorem SEvaluates.toSeval {ρ : Env} {e : SExpr} {R : Result} (h : SEvaluates ρ e R) :
    seval ρ e = R := by
  induction h with
  | lit m => exact rfl
  | var x => exact rfl
  | transOk _ ih =>
    rw [seval_trans, ih]
    rfl
  | transError _ ih =>
    rw [seval_trans, ih]
    rfl
  | addLeftError _ _ ih =>
    rw [seval_add, ih]
    rfl
  | addRightError _ _ ihL ihR =>
    rw [seval_add, ihL]
    simp only [Except.bind, ihR]
  | addOk _ _ hr hc ihL ihR =>
    rw [seval_add, ihL]
    simp only [Except.bind, ihR]
    exact addMatrices_ok _ _ hr hc
  | addMismatch _ _ hne ihL ihR =>
    rw [seval_add, ihL]
    simp only [Except.bind, ihR]
    exact addMatrices_mismatch _ _ hne
  | scaleOk a _ ih =>
    rw [seval_scale, ih]
    rfl
  | scaleError a _ ih =>
    rw [seval_scale, ih]
    rfl

theorem seval_has_derivation (ρ : Env) (e : SExpr) : SEvaluates ρ e (seval ρ e) := by
  induction e with
  | lit m => exact .lit m
  | var x => exact .var x
  | trans e ih =>
    rw [seval_trans]
    cases h : seval ρ e with
    | ok m =>
      rw [h] at ih
      exact .transOk ih
    | error d =>
      rw [h] at ih
      exact .transError ih
  | add l r ihL ihR =>
    rw [seval_add]
    cases hl : seval ρ l with
    | error d =>
      rw [hl] at ihL
      exact .addLeftError r ihL
    | ok a =>
      rw [hl] at ihL
      simp only [Except.bind]
      cases hr : seval ρ r with
      | error d =>
        rw [hr] at ihR
        exact .addRightError ihL ihR
      | ok b =>
        rw [hr] at ihR
        simp only []
        by_cases h : a.rows = b.rows ∧ a.cols = b.cols
        · rw [addMatrices_ok a b h.1 h.2]
          exact .addOk ihL ihR h.1 h.2
        · rw [addMatrices_mismatch a b h]
          exact .addMismatch ihL ihR h
  | scale a e ih =>
    rw [seval_scale]
    cases h : seval ρ e with
    | ok m =>
      rw [h] at ih
      exact .scaleOk a ih
    | error d =>
      rw [h] at ih
      exact .scaleError a ih

theorem sevaluates_iff {ρ : Env} {e : SExpr} {R : Result} :
    SEvaluates ρ e R ↔ seval ρ e = R :=
  ⟨SEvaluates.toSeval, fun h => h ▸ seval_has_derivation ρ e⟩
```

## C02-ZERO
%%%
tag := "sol-C02-ZERO"
%%%

The candidate fails in $`ρ_D`. In the child addition, _A-dim_ (`addMismatch`) produces an error first. The failure rule for scalar multiples (`scaleError`) passes that error on, so no success can arise. The factor 0 is one of the factors this rule accepts. By the correspondence of [C02-BRANCH](chapter-02/index.html#C02-BRANCH), that error is the only result of the expression in $`ρ_D`.

```lean -keep
def zeroTimesSum : SExpr := .scale 0 (.add (.var "x") (.lit B))
def Z23 : Matrix := ⟨2, 3, fun _ _ => 0⟩

theorem zero_ok : seval ρA zeroTimesSum = .ok (scaleMatrix 0 S) := rfl

theorem zero_entries : view (scaleMatrix 0 S) = view Z23 := rfl

theorem zero_error : SEvaluates ρD zeroTimesSum (.error dDB) :=
  .scaleError 0 (.addMismatch (.var "x") (.lit B) (fun h => by cases h.1))

theorem zero_const_differs : seval ρD zeroTimesSum ≠ seval ρD (.lit Z23) := by
  intro h
  cases h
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
