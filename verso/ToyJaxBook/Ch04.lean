import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Ch01
import ToyJaxBook.Ch02

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Rewriting under a semantic invariant" =>
%%%
tag := "ch04"
file := "chapter-04"
%%%

*Goals.* By the end of this chapter you can do the following.

* Find inputs that expose a rewrite that drops a single transpose: a rectangle changes the shape, and a nonsymmetric square changes an entry.
* State a rewrite's correctness as a local law for one node and lift it to every expression with `walk_value`, as `fold_value` does.
* Extend the optimizer to fold a transpose of a literal, check the new tree's structure, and prove that evaluation is preserved (C04-LITERAL).
* Explain why a test of values alone accepts a rule that removes nothing, and prove the structural fact as a separate claim (C04-WORKSHOP).

Chapter 3 proved by structural induction that rebuilding a tree preserves its evaluated result for every expression and environment. That transformation puts every node back where it was, so it saves no work. An optimizer removes nodes, and removing the wrong node changes the matrix that comes out.

This chapter adds Toy JAX's optimizer: a rewrite that eliminates consecutive transposes. The traversal `walk` applies the local rule `cancelPair` at every transpose. Chapter 1’s `transpose_twice` justifies the local rule, and Chapter 3’s induction lifts it to `fold_value`: the folded tree returns the same matrix or the same shape error for every expression and environment. Value preservation alone does not show that anything was removed, so structural checks such as `pair_shape` inspect the output tree separately. Chapter 6 will reuse `fold_value`.

```lean -show
namespace Chapter04

open Chapter01 (Matrix sample column transpose transpose_twice)
open Chapter02 (Expr Env eval inputs observe)
```

# When can you detect a dropped single transpose?
%%%
tag := "ch04-s1"
%%%

We keep Chapter 2’s expressions and evaluator. `walk combine` keeps the leaves and visits both children of an addition in order. At a transpose, it transforms the child first, then lets `combine` decide what to return for the outer transpose. The faulty `badDrop` returns the child itself, so every transpose disappears.

```lean
def walk (combine : Expr → Expr) : Expr → Expr
  | .lit m => .lit m
  | .var name => .var name
  | .trans e => combine (walk combine e)
  | .add l r => .add (walk combine l) (walk combine r)

def badDrop (child : Expr) : Expr := child

def probe : Expr := .trans (.var "x")

def symmetric : Matrix :=
  ⟨2, 2, fun i j => Int.ofNat (i.val + j.val)⟩

def asymmetric : Matrix :=
  ⟨2, 2, fun i j => Int.ofNat (2 * i.val + j.val)⟩
```

`probe` is `transpose x`. A symmetric 2×2 input can give the same result before and after `badDrop`. What changes when x is the rectangular `sample`? For a nonsymmetric square, predict each shape and the entry at (0, 1).

::::disclosure
Open after predicting · Check what dropping one transpose does

```
lake build Chapter04
lake env lean Chapter04/Start.lean
```

```lean
def trial (m : Matrix) :=
  let ρ := inputs m m
  (observe ρ probe, observe ρ (walk badDrop probe))
```

```lean (name := tryBad)
#eval trial symmetric
#eval trial sample
#eval trial asymmetric
```

```leanOutput tryBad
(Chapter02.Observation.ok ((2, 2), [[0, 1], [1, 2]]), Chapter02.Observation.ok ((2, 2), [[0, 1], [1, 2]]))
```

```leanOutput tryBad
(Chapter02.Observation.ok ((3, 2), [[-2, 1], [-1, 2], [0, 3]]),
 Chapter02.Observation.ok ((2, 3), [[-2, -1, 0], [1, 2, 3]]))
```

```leanOutput tryBad
(Chapter02.Observation.ok ((2, 2), [[0, 2], [1, 3]]), Chapter02.Observation.ok ((2, 2), [[0, 1], [2, 3]]))
```

Each pair lists the original followed by the result with the transpose removed. The symmetric 2×2 case gives \[\[0, 1\], \[1, 2\]\] both times. With the rectangle, the original gives 3×2 and the faulty result gives 2×3. With the nonsymmetric square, the shape stays the same, but entry (0, 1) is 2 in the original and 1 in the faulty result.
::::

# Remove only consecutive pairs
%%%
tag := "ch04-s2"
%%%

Consider the outer transpose. If the already transformed child is `.trans inner`, remove the outer and inner transpose together, leaving `inner`. Otherwise put the outer transpose back. Since `walk` visits each addition branch separately, transposes in different branches do not form a pair.

```lean
def cancelPair : Expr → Expr
  | .trans inner => inner
  | child => .trans child

def nested : Expr :=
  .add (.trans probe) (.trans (.trans (.var "y")))
```

Predict the resulting syntax. Which constructor should remain after `transpose x` and `transpose (transpose x)`? The expression `nested` has one double transpose on each side of an addition. What addition remains after visiting both sides?

```lean
theorem single_shape : walk cancelPair probe = probe := by
  rfl

theorem pair_shape : walk cancelPair (.trans probe) = .var "x" := by
  rfl

theorem nested_shape : walk cancelPair nested = .add (.var "x") (.var "y") := by
  rfl
```

These three equalities compare abstract syntax trees. A candidate that always puts the outer transpose back preserves evaluated results but fails the test that requires removing both transposes. A candidate that drops every transpose may pass on a double transpose input, but it fails the test that requires keeping a single transpose.

# Lift the local law to every expression
%%%
tag := "ch04-s3"
%%%

The local law says that evaluating the folded expression agrees with evaluating its child and applying a transpose to the successful result. Here `Except.map` applies the function to the matrix inside `.ok` and carries the same `.error` through.

```lean
theorem cancelPair_value (ρ : Env) (child : Expr) :
    eval ρ (cancelPair child) = (eval ρ child).map transpose := by
  cases child with
  | lit m => rfl
  | var name => rfl
  | add l r => rfl
  | trans inner =>
    simp only [cancelPair, eval]
    cases eval ρ inner with
    | error reason => rfl
    | ok m =>
      change Except.ok m = Except.ok (transpose (transpose m))
      rw [transpose_twice]
```

When the child is a transpose, split on the result of evaluating `inner`. An error remains the same on both sides. For success, Chapter 1’s `transpose_twice` gives back the same matrix, including its shape and all its entries. With any other child, the outer transpose remains and the equation holds by definition.

```lean
theorem walk_value {ρ : Env} (combine : Expr → Expr)
    (localLaw : ∀ child, eval ρ (combine child) = (eval ρ child).map transpose)
    (e : Expr) : eval ρ (walk combine e) = eval ρ e := by
  induction e with
  | lit m => rfl
  | var name => rfl
  | trans child ih =>
    change eval ρ (combine (walk combine child)) = (eval ρ child).map transpose
    rw [localLaw, ih]
  | add l r ihL ihR =>
    simp only [walk, eval]
    rw [ihL, ihR]

theorem fold_value (ρ : Env) (e : Expr) :
    eval ρ (walk cancelPair e) = eval ρ e :=
  walk_value cancelPair (cancelPair_value ρ) e
```

For the whole traversal, induct on the expression as in Chapter 3. At a transpose, use the local law to rewrite the result of `combine` and then apply the child hypothesis. At an addition, apply both hypotheses in their respective positions. The evaluator then adds the same values in the same order or returns the same error. `fold_value` specializes this proof to our rule for every expression and environment.

```lean (name := tryFold)
#eval [observe (inputs sample sample) nested,
       observe (inputs sample sample) (walk cancelPair nested)]
#eval [observe (inputs sample column) nested,
       observe (inputs sample column) (walk cancelPair nested)]
```

```leanOutput tryFold
[Chapter02.Observation.ok ((2, 3), [[-4, -2, 0], [2, 4, 6]]),
 Chapter02.Observation.ok ((2, 3), [[-4, -2, 0], [2, 4, 6]])]
```

```leanOutput tryFold
[Chapter02.Observation.error (Chapter02.EvalError.shapeMismatch (2, 3) (3, 1)),
 Chapter02.Observation.error (Chapter02.EvalError.shapeMismatch (2, 3) (3, 1))]
```

If x and y are both the 2×3 `sample`, the input `nested` and its folded form each return a 2×3 matrix with entries \[\[−4, −2, 0\], \[2, 4, 6\]\]. If only y changes to a 3×1 matrix, both return `shapeMismatch (2, 3) (3, 1)`. The structure theorem above checks the tree change independently of the environment.

## C04-LITERAL · Also fold a transpose of a literal
%%%
tag := "C04-LITERAL"
%%%

Implement `foldLiteral`. When the child is a matrix literal, return a new literal containing its transpose. For every other child, use the existing double transpose rule. Draw the results for `transpose (literal sample)` and `transpose (transpose z)`, and record the shape and entries inside the first result. Then prove the equality of evaluations for every input.

```
lake build Chapter04
cp -n exercises/04/C04-LITERAL.lean MyC04Literal.lean
python3 check_exercise.py C04-LITERAL MyC04Literal.lean
```

In PowerShell, use `Copy-Item source destination` with a fresh destination filename. The checker tests the new literal constructor and its matrix contents separately, and checks that a double transpose of z still reduces to the variable. An expression that evaluates to the right result can still fail a structure check. Open the hints one at a time if you need them. [Solution](chapter-04/index.html#sol-C04-LITERAL)

:::disclosure
Hint 1 · Build the result of folding a literal

Once you extract m from the child, which constructor should hold the computed matrix?
:::

:::disclosure
Hint 2 · Check the two cases separately

For the literal example, check the axes and entries after transposition. Send a double transpose of a variable through the existing rule.
:::

:::disclosure
Hint 3 · Reuse the traversal proof

Write the local equality that walk\_value requires and split it by the child constructor.
:::

## C04-WORKSHOP · Simplify a price tag
%%%
tag := "C04-WORKSHOP"
%%%

A tag either holds a price or adds a fee. Inspect just the outer constructor. For a zero fee return its child exactly as supplied, even if that child starts with another zero fee. Return a plain price unchanged. For a positive fee retain its amount and the entire original child. Thus a fee of 2 around a price of 3 must still have both nodes after this step. Prove that the cost is preserved and that the zero-fee case returns its child. If your implementation needs a separate proof of the unchanged cases, the starter gives the optional unchangedTags signature.

Try `constructor <;> intro t <;> rfl` with the starter rule. Only `simplify (Tag.fee 0 t) = t` remains. Explain why the price test alone accepts this rule.

```
cp -n exercises/04/C04-WORKSHOP.lean My04Workshop.lean
python3 check_exercise.py C04-WORKSHOP My04Workshop.lean
```

On the first check, read `unsolved goals` and the target to the right of `⊢`. [Solution](chapter-04/index.html#sol-C04-WORKSHOP)

:::disclosure
Hint 1 · Compare with the identity rule

Identity preserves the price. Does it remove a constructor?
:::

:::disclosure
Hint 2 · Split on the constructors

Split on the outer tag, then on the fee. No recursion into the child is required.
:::

# Looking ahead
%%%
tag := "ch04-s4"
%%%

Every program so far is a tree, and `eval` runs it by recursion into its children. Compiled code is different: a flat list of instructions read from left to right. Chapter 5 adds this second, target language. Its stack instructions load inputs, push literals, transpose and add, a run function executes them on a stack, and a sequencing law says what happens when two instruction lists are joined. Because this chapter's preservation theorem holds for every tree, the compiler of Chapter 6 can start from the folded expression and still aim for the original returned matrix or shape error.

# Solutions
%%%
tag := "ch04-solutions"
number := false
%%%

## C04-LITERAL
%%%
tag := "sol-C04-LITERAL"
%%%

Folding a literal performs the same matrix operation that evaluation would perform later. Use `cancelPair_value` for the cases delegated to the existing rule, and pass the local law to `walk_value` to prove the claim for every expression.

```lean -keep
def foldLiteral : Expr → Expr
  | .lit m => .lit (transpose m)
  | child => cancelPair child

theorem foldLiteral_value (ρ : Env) (e : Expr) :
    eval ρ (walk foldLiteral e) = eval ρ e := by
  apply walk_value
  intro child
  cases child with
  | lit m => rfl
  | var name => exact Chapter04.cancelPair_value ρ (.var name)
  | trans inner => exact Chapter04.cancelPair_value ρ (.trans inner)
  | add l r => exact Chapter04.cancelPair_value ρ (.add l r)
```

## C04-WORKSHOP
%%%
tag := "sol-C04-WORKSHOP"
%%%

The rule removes a fee node only when its amount is zero and returns every other tag unchanged, so the cost is preserved in each case and the zero-fee case holds by `rfl`.

```lean -keep
inductive Tag where
  | price (n : Nat)
  | fee (n : Nat) (inner : Tag)

def cost : Tag → Nat
  | .price n => n
  | .fee n t => cost t + n

def simplify : Tag → Tag
  | .fee 0 t => t
  | t => t

theorem tagRule : (∀ t, cost (simplify t) = cost t) ∧ (∀ t, simplify (.fee 0 t) = t) := by
  constructor
  · intro t
    cases t with
    | price n => rfl
    | fee n t => cases n <;> rfl
  · intro t
    rfl
```

```lean -show
end Chapter04
```
