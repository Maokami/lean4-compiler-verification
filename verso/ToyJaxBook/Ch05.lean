import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Ch04

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Correctness of an Optimizer: Traversal, Preservation, Normal Forms" =>
%%%
tag := "ch05"
file := "chapter-05"
%%%

:::chapterGuide
*In this chapter.* Define the one-pass optimizer `opt` by a traversal, lift a local law to semantic preservation by structural induction, and prove that the output contains no adjacent pair of transposes.

*Prerequisites.* Chapter 4 semantic equivalence, Lemma 4.3, Lemma 4.4 (congruence), and structural induction on expressions.

*Next.* Chapter 6 introduces the stack machine and instruction sequences that serve as the compiler target.
:::

*Lean 4* · [ToyJaxBook.Core.Ch05](lean/Ch05.html) (optimizer) · [All Lean sources](lean/index.html)

If the evaluation of Chapters 1 and 2 is an idealized interpreter, then the rewrite rules of Chapter 4 are an idealized optimizer. The interpreter takes one expression and one input and returns a value or the first error. The optimizer rewrites the form of an expression before it sees any input. When you close this chapter you should be able to state, for a given transformation, "is the meaning preserved?" and "are the double transposes gone?" as two separate claims with two separate proofs. Concretely, you will prove Theorem 5.2, which says that the optimizer that erases pairs of transposes preserves the value and the first error in every environment, and Theorem 5.4, which says that its output contains no pair of adjacent transposes.

Consider a transformation that changes nothing. It returns the original expression, so it passes every comparison of Chapter 4. Yet nobody would say that it erased the double transposes. Then what condition should "erased" demand? This chapter splits the demand in two. Theorem 5.2 says that a transformation does not change the result, and Theorem 5.4 says that no two consecutive transposes remain anywhere in the output. The identity transformation satisfies only the first.

```lean -show
namespace Chapter05

open Chapter01 (Matrix shape transpose transpose_twice sample column view toRows)
open Chapter01 (scaleMatrix)
open Chapter02 (Expr Env eval inputs observe Observation EvalError SExpr seval)
open Chapter04
```

# Erasing everything in one traversal
%%%
tag := "opt-traversal"
%%%

The rules do not say which pair to erase. To put them into a compiler we need a function that takes an input expression and returns one expression. The simplest design traverses the expression once from the bottom up and, at every transpose it meets, decides by looking at the already folded child. The function $`\mathrm{walk}\ f` performs the traversal itself, and its argument $`f` decides what to do with one layer of transpose.

*Definition 5.1 (Traversal and optimization).* $`\mathrm{walk}\ f` leaves literals and variables as they are, folds the two children of an addition each in place, and at a transpose $`T(c)` first folds the child $`c` and then applies $`f` to the result. $`\mathrm{cancelPair}(c)` returns $`d` if $`c=T(d)`, and $`T(c)` otherwise. The optimizer is $`\mathrm{opt}=\mathrm{walk}\ \mathrm{cancelPair}`.

```lean (name := walk)
def walk (f : Expr → Expr) : Expr → Expr
  | .lit m => .lit m
  | .var x => .var x
  | .trans e => f (walk f e)
  | .add l r => .add (walk f l) (walk f r)
```

```lean (name := cancelPair)
def cancelPair : Expr → Expr
  | .trans d => d
  | c => .trans c

def opt (e : Expr) : Expr := walk cancelPair e
```

$`\mathrm{cancelPair}` does the following job: "in the newly built $`T(c)`, if $`c` itself already starts with $`T`, erase that pair". If $`c` is a literal, a variable or an addition there is no pair, so it wraps the $`T` as it is. $`\mathrm{walk}` calls this function only after folding the child, so the function may trust that the child is already folded. The table below shows the folding from the inside out. For example, $`E` gets $`x+⟨B⟩` on the inside because both leaves of the addition node stay as they are; at the inner transpose $`c=x+⟨B⟩` is an addition, so it becomes $`T(x+⟨B⟩)`; and at the outer transpose $`c` starts with $`T`, so the pair is erased and $`x+⟨B⟩` remains.

:::table +header
*
  * Expression
  * Folding from the inside out
  * Result of $`\mathrm{opt}`
*
  * $`T(x)`
  * $`\mathrm{cancelPair}(x)=T(x)`
  * $`T(x)`
*
  * $`T(T(x))`
  * $`T(x)` → $`\mathrm{cancelPair}(T(x))=x`
  * $`x`
*
  * $`T(T(T(x)))`
  * $`T(x)` → $`x` → $`\mathrm{cancelPair}(x)=T(x)`
  * $`T(x)`
*
  * $`E=T(T(x+⟨B⟩))`
  * $`x+⟨B⟩` → $`\mathrm{cancelPair}(x+⟨B⟩)=T(x+⟨B⟩)` → $`\mathrm{cancelPair}(T(x+⟨B⟩))=x+⟨B⟩`
  * $`x+⟨B⟩`
:::

Lean checks the four rows of the table with `rfl`, because unfolding the definitions on both sides computes the same expression. This chapter goes further and lifts such computed examples to the universal Theorem 5.4.

```lean (name := opt_examples)
example : opt (.trans (.var "x")) = .trans (.var "x") := rfl
example : opt (.trans (.trans (.var "x"))) = .var "x" := rfl
example : opt (.trans (.trans (.trans (.var "x")))) = .trans (.var "x") := rfl
example : opt bigE = sumExpr := rfl
```

```lean -show
#guard observe ρA (opt bigE) == observe ρA bigE
#guard observe ρD (opt bigE) == observe ρD bigE
```

$`\mathrm{opt}` is a function, not a rule, but its results agree with the rules. $`T(T(T(x)))` gives $`T(x)` whichever position is erased, and the function also returns $`T(x)`. What this chapter proves, however, is not "the function's result is the rules' result" but "the function does not change the meaning". That $`\mathrm{opt}(e)` can be reached from $`e` by finitely many rule uses is a separate property, treated in the homework problem [C05-REACH](chapter-05/index.html#C05-REACH). The property that Theorem 5.2 proves is $`P(e):\ \mathrm{walk}\ f\ e≈e`, by induction on the structure of the expression. Let us first make the induction principle explicit. Expressions are finite trees, so the following holds.

*Structural induction on expressions.* If a property $`P` holds (i) for every literal $`⟨m⟩` and (ii) for every variable $`x`, (iii) $`P(c)` implies $`P(T(c))`, and (iv) $`P(l)` and $`P(r)` imply $`P(l+r)`, then $`P(e)` holds for every expression $`e`.

Here is why. If some expression had $`P(e)` false, there would be a smallest such expression. If it is a leaf, (i) or (ii) rules it out; if it is a transpose or an addition, its children are smaller and satisfy $`P`, so (iii) or (iv) rules it out. Either way we have a contradiction. The premises $`P(c)`, $`P(l)` and $`P(r)` of (iii) and (iv) are the *induction hypotheses*. In this induction on expressions, those two items are the only places where induction hypotheses arise. In the rule induction of §4.3 and §4.4 the derivation tree is the object of the induction and the premises of the rules are the induction hypotheses. Here we split into cases by the form of the expression itself.

The condition to demand of the $`f` we pass to $`\mathrm{walk}` is a local law. When $`\mathrm{walk}` applies $`f`, the child is already folded, so we cannot know its form. So $`f` must correctly stand in for $`T(c)` for _every_ child $`c`. We first check this condition for $`\mathrm{cancelPair}`. If $`c=T(d)`, then $`\mathrm{cancelPair}(c)=d`, and Lemma 4.3 with symmetry gives $`d≈T(T(d))=T(c)`. If $`c` is anything else, then $`\mathrm{cancelPair}(c)=T(c)`, and reflexivity suffices.

*Theorem 5.2 (Preservation by a local rule).* If a function $`f:\mathrm{Expr}→\mathrm{Expr}` satisfies $`f(c)≈T(c)` for every child $`c`, then $`\mathrm{walk}\ f\ e≈e` for every expression $`e`. In particular $`\mathrm{opt}(e)≈e`.

_Proof._ We prove $`P(e):\ \mathrm{walk}\ f\ e≈e` by structural induction on $`e`.

_Case leaf ($`e=⟨m⟩` or $`e=x`)._ $`\mathrm{walk}` returns a leaf unchanged, so $`\mathrm{walk}\ f\ e=e` and reflexivity applies.

_Case $`e=T(c)`._ The induction hypothesis is $`\mathrm{walk}\ f\ c≈c`. By definition $`\mathrm{walk}\ f\ (T(c))=f(\mathrm{walk}\ f\ c)`. We connect this expression to $`T(c)` in two steps. The first step is the local law: putting $`\mathrm{walk}\ f\ c` in the place of the child gives $`f(\mathrm{walk}\ f\ c)≈T(\mathrm{walk}\ f\ c)`. The second step moves the induction hypothesis inside the transpose (Lemma 4.4 ⓐ): $`T(\mathrm{walk}\ f\ c)≈T(c)`. Joining the two steps by transitivity gives the following chain.

$$`\begin{gathered}\mathrm{walk}\ f\ (T(c))\;=\;f(\mathrm{walk}\ f\ c)\;≈\;T(\mathrm{walk}\ f\ c)\;≈\;T(c)\end{gathered}`

The second step is the same congruence argument as the InT case of Theorem 4.5.

_Case $`e=l+r`._ There are two induction hypotheses, $`\mathrm{walk}\ f\ l≈l` and $`\mathrm{walk}\ f\ r≈r`. By definition $`\mathrm{walk}\ f\ (l+r)=(\mathrm{walk}\ f\ l)+(\mathrm{walk}\ f\ r)`. Applying (ⓑ) to the left induction hypothesis shows that this expression is equivalent to $`l+(\mathrm{walk}\ f\ r)`, and applying (ⓒ) to the right induction hypothesis shows that this in turn is equivalent to $`l+r`. This is the same argument as in the InL and InR cases.

Finally, for $`f=\mathrm{cancelPair}` the check above discharges the assumption of the local law, so $`\mathrm{opt}(e)≈e`. □

A table of where each induction hypothesis comes from and where it is used shows the structure of the proof at a glance.

:::table +header
*
  * Current node
  * Received as induction hypothesis
  * Where it is used
*
  * literal, variable
  * nothing
  * The definition computes directly.
*
  * $`T(c)`
  * $`\mathrm{walk}\ f\ c≈c`
  * The argument of the local law is $`\mathrm{walk}\ f\ c`; the induction hypothesis is used inside the transpose (congruence ⓐ).
*
  * $`l+r`
  * $`\mathrm{walk}\ f\ l≈l` and $`\mathrm{walk}\ f\ r≈r`
  * The left one in congruence ⓑ, the right one in congruence ⓒ.
:::

Let us check what this theorem guarantees for the two inputs at the start of the chapter. Since $`\mathrm{opt}(E)=x+⟨B⟩`, the theorem guarantees $`E≈x+⟨B⟩`. This means that both expressions give the value $`S` in $`ρ_A` and the error $`\mathrm{mismatch}(3×1,\,2×3)` in $`ρ_D`. It generalizes the two columns of the table in the introduction to every environment.

The Lean proof splits into the same four cases with `induction e with`. It first proves, however, a form with one fixed environment. `walk_value` demands an environment `ρ` and the local law only in that environment. The two leaf branches are `rfl`. In the transpose branch the goal is `eval ρ (walk f (.trans c)) = eval ρ (.trans c)`, so we use `change` to restate it in the unfolded form `eval ρ (f (walk f c)) = (eval ρ c).map transpose`. Then the first step of `rw [law, ih]` uses the local law at that place to produce `(eval ρ (walk f c)).map transpose`, and the second step uses the induction hypothesis to turn the result of the child into `eval ρ c`. Once the two sides agree, `rw` closes the proof. In the addition branch, `ihL` and `ihR` are used once each, for the left and the right result.

```lean (name := walk_value)
theorem walk_value {ρ : Env} (f : Expr → Expr)
    (law : ∀ c, eval ρ (f c) = (eval ρ c).map transpose) (e : Expr) :
    eval ρ (walk f e) = eval ρ e := by
  induction e with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    change eval ρ (f (walk f c)) = (eval ρ c).map transpose
    rw [law, ih]
  | add l r ihL ihR =>
    simp only [walk, eval]
    rw [ihL, ihR]
```

This proof has two places where it is easy to trip. The first is that `rw` does not unfold definitions by itself. Using `rw [law]` without `change`, the left side of the goal is `eval ρ (walk f c.trans)`, so the pattern `eval ρ (f ?c)` is not found. The order matters too. Using `rw [ih]` first, after `change`, fails because `eval ρ (f (walk f c))` in the goal does not contain `eval ρ (walk f c)`: `walk f c` is hidden as the argument of `f`. The fragment below pins these two failures with `fail_if_success`. The actual errors are “Did not find an occurrence of the pattern `eval ρ (f ?c)`” and “… `eval ρ (walk f c)`”, respectively.

```lean (name := pitfall_rw)
example {ρ : Env} (f : Expr → Expr)
    (law : ∀ c, eval ρ (f c) = (eval ρ c).map transpose)
    (c : Expr) (ih : eval ρ (walk f c) = eval ρ c) :
    eval ρ (walk f (.trans c)) = eval ρ (.trans c) := by
  fail_if_success rw [law]
  change eval ρ (f (walk f c)) = (eval ρ c).map transpose
  fail_if_success rw [ih]
  rw [law, ih]
```

The second is that Definition 4.1 contains `∀ ρ`. If we use a theorem proved for a fixed environment, like `walk_value`, directly for `opt e ≈ e`, Lean reports a “Type mismatch”, because the goal has the form `∀ ρ, …`. The second line of the error message shows the environment as unknown, as in `eval ?m.3 (walk cancelPair e) = eval ?m.3 e`. The fix is to introduce an environment with `fun ρ => …` first. `walk_equiv` in the next fragment is this wrapper. The local-law assumption reads as `∀ c, f c ≈ .trans c`, and `law c ρ` is equal by definition to the equation that `walk_value` demands, because `eval ρ (.trans c)` is the same as `(eval ρ c).map transpose`. `cancelPair_equiv` is the check we made earlier. The second clause of `cancelPair` takes every child that is not a transpose, so we must split into the four constructors with `cases c` before `cancelPair c` computes in each case.

```lean (name := cancelPair_equiv)
theorem cancelPair_equiv (c : Expr) : cancelPair c ≈ .trans c := by
  cases c with
  | trans d => exact equiv_symm (trans_trans d)
  | lit m => exact equiv_refl _
  | var x => exact equiv_refl _
  | add l r => exact equiv_refl _
```

```lean (name := walk_equiv)
theorem walk_equiv (f : Expr → Expr) (law : ∀ c, f c ≈ .trans c) (e : Expr) :
    walk f e ≈ e :=
  fun ρ => walk_value f (fun c => law c ρ) e

theorem opt_equiv (e : Expr) : opt e ≈ e :=
  walk_equiv cancelPair cancelPair_equiv e
```

:::disclosure
Lean 4 formalization · `Chapter05.opt_equiv`

The companion module `ToyJaxBook.Core.Ch05` proves semantic preservation of the optimizer in `opt_equiv`. [View full proof](lean/Ch05.html#opt_equiv).
:::

All this is one structure: a local law for one node, lifted by a traversal to the whole tree, and then to the optimizer. The same structure is used again in Chapter 7: the theorem that translating and running an optimized expression keeps the result of the original expression uses `opt_equiv`.

# Are the pairs really gone?
%%%
tag := "no-pair"
%%%

Theorem 5.2 says that $`\mathrm{opt}` does not change the result, but it does not say that the double transposes are gone, because a transformation that does nothing satisfies the same conclusion. $`\mathrm{unchanged}(e)=e` gives the same result in every $`ρ`, so it satisfies the conclusion of Theorem 5.2. There is also $`\mathrm{walk}\ T`, which only rebuilds the expression. This traversal puts the $`T` back at every transpose, so it satisfies the local law $`T(c)≈T(c)`, and Theorem 5.2 guarantees $`\mathrm{walk}\ T\ e≈e`. Both transformations return their input unchanged. Theorem 5.2 alone cannot tell $`\mathrm{opt}` apart from them. The claim that the double transposes are gone is a property different from preservation, so it needs a different definition and a different proof.

The property we need is "nowhere in the output is there a transpose directly below a transpose". This is a condition on _every_ subtree of the expression. Looking only at the root, $`⟨B⟩+T(T(x))` is an addition and passes the condition, yet its right child contains a pair. So the definition recurses along the structure of the expression.

*Definition 5.3 (NoPair).* $`\mathrm{NoPair}(e)` is the proposition defined by the following recursion. It is true for literals and variables. For $`l+r` it is $`\mathrm{NoPair}(l)∧\mathrm{NoPair}(r)`. For $`T(c)` it says that $`c` does not start with a transpose and $`\mathrm{NoPair}(c)`.

For example, $`x+⟨B⟩` is $`\mathrm{NoPair}`, and $`T(x)+T(⟨B⟩)` is $`\mathrm{NoPair}` too, because its two transposes sit on a variable and a literal. $`T(T(x))` is not $`\mathrm{NoPair}`, since $`c=T(x)` starts with a transpose, and $`⟨B⟩+T(T(x))` is not either, because it fails in the right child. In Lean we write "does not start with a transpose" as the auxiliary proposition `notTrans` and define `NoPair` as a recursive function that returns a `Prop` value. Each pattern corresponds to one constructor, so the definition reads like rules. That `notTrans` returns `False` at a transpose expresses "there is a pair".

```lean (name := NoPair)
def notTrans : Expr → Prop
  | .trans _ => False
  | _ => True

def NoPair : Expr → Prop
  | .lit _ | .var _ => True
  | .add l r => NoPair l ∧ NoPair r
  | .trans e => notTrans e ∧ NoPair e
```

*Theorem 5.4 (Structure of the output tree).* For every expression $`e`, $`\mathrm{NoPair}(\mathrm{opt}(e))`.

_Proof._ First we show an auxiliary fact: if $`\mathrm{NoPair}(c)` then $`\mathrm{NoPair}(\mathrm{cancelPair}(c))`. If $`c=T(d)`, then $`\mathrm{cancelPair}(c)=d`, and the second component of $`\mathrm{NoPair}(T(d))` is $`\mathrm{NoPair}(d)`. If $`c` is not a transpose, then $`\mathrm{cancelPair}(c)=T(c)`. Here $`c` does not start with a transpose and the assumption gives $`\mathrm{NoPair}(c)`, so $`\mathrm{NoPair}(T(c))`.

Now comes structural induction on $`e`. _Case leaf._ True. _Case $`e=T(c)`._ $`\mathrm{opt}(T(c))=\mathrm{cancelPair}(\mathrm{opt}(c))`. The induction hypothesis gives $`\mathrm{NoPair}(\mathrm{opt}(c))`, and the auxiliary fact shows that wrapping $`\mathrm{cancelPair}` around it keeps $`\mathrm{NoPair}`. _Case $`e=l+r`._ Pairing the two induction hypotheses gives $`\mathrm{NoPair}(\mathrm{opt}(l)+\mathrm{opt}(r))`. □

The first case of the auxiliary fact does the most work in this proof. If the folded child $`c'=\mathrm{opt}(c)` is $`T(d)`, then $`T(c')=T(T(d))` is a pair, so $`\mathrm{cancelPair}` erases that pair and leaves $`d`. The induction hypothesis says that $`c'` is already $`\mathrm{NoPair}`, so $`d` contains no pair either. In the other cases, adding $`T(c')` creates no new pair. This proof uses only the two cases of $`\mathrm{cancelPair}`, so preservation of meaning does not follow from this auxiliary fact alone. Theorem 5.2 proves preservation of meaning separately.

Check it on a concrete expression. $`\mathrm{opt}(⟨B⟩+T(T(T(x))))` folds both children of the addition and gives $`⟨B⟩+T(x)`. That the right child becomes $`T(x)` we saw in the table above. By definition, $`\mathrm{NoPair}(⟨B⟩+T(x))` is the conjunction of $`\mathrm{NoPair}(⟨B⟩)` and $`\mathrm{NoPair}(T(x))`. The first is true because it is a literal. The second is the conjunction of "$`x` does not start with a transpose" (true, it is a variable) and $`\mathrm{NoPair}(x)` (true). The original expression $`⟨B⟩+T(T(T(x)))`, on the other hand, is not $`\mathrm{NoPair}`: in the right child, the first component of $`\mathrm{NoPair}(T(T(T(x))))`, "$`T(T(x))` does not start with a transpose", is false. Theorem 5.4 makes this check for every expression at once.

The Lean proof has the same structure. The `cases c` in `cancel_normal` splits into four constructors for the same reason as in `cancelPair_equiv` earlier. `h.2` takes the second component of `NoPair (.trans d)`, and `⟨True.intro, h⟩` builds the pair saying that `notTrans` holds and `NoPair` holds.

```lean (name := cancel_normal)
theorem cancel_normal (c : Expr) (h : NoPair c) : NoPair (cancelPair c) := by
  cases c with
  | trans d => exact h.2
  | lit m => exact ⟨True.intro, h⟩
  | var x => exact ⟨True.intro, h⟩
  | add l r => exact ⟨True.intro, h⟩
```

```lean (name := opt_normal)
theorem opt_normal (e : Expr) : NoPair (opt e) := by
  induction e with
  | lit m => trivial
  | var x => trivial
  | trans c ih => exact cancel_normal _ ih
  | add l r ihL ihR => exact ⟨ihL, ihR⟩
```

Now compare the two counterexamples. The word "identity" is used at two levels, so we must first tell them apart. The _whole_ transformation may be the identity, or the _local function_ passed to the traversal $`\mathrm{walk}` may be the identity. The table below collects which transformation satisfies and which violates each theorem.

:::table +header
*
  * Transformation
  * Level that is the identity
  * Theorem 5.2 (preservation of meaning)
  * Theorem 5.4 (NoPair)
*
  * $`\mathrm{unchanged}`, $`\mathrm{walk}\ T`
  * whole transformation
  * satisfied
  * violated: $`T(T(x))` remains.
*
  * $`\mathrm{walk}\ \mathrm{badDrop}`
  * local function ($`\mathrm{badDrop}(c)=c`)
  * violated: $`T(x)` becomes $`x`.
  * satisfied: no transposes.
*
  * $`\mathrm{opt}`
  * neither
  * satisfied
  * satisfied
:::

The transformation in the first row keeps the meaning but has no structure. For $`e=T(T(x))`, $`\mathrm{unchanged}(e)=e`, and $`\mathrm{notTrans}(T(x))`, the first component of $`\mathrm{NoPair}(e)`, is false. The $`\mathrm{walk}\ \mathrm{badDrop}` of the second row has the structure but loses the meaning. This transformation erases every transpose, so its output contains no transpose at all, and $`\mathrm{NoPair}(\mathrm{walk}\ \mathrm{badDrop}\ e)` holds for every expression. Viewed as a local function too, $`\mathrm{NoPair}(c)` trivially implies $`\mathrm{NoPair}(\mathrm{badDrop}(c))`. Instead, it violates the _assumption_ of Theorem 5.2. With $`c=x` and $`ρ=ρ_A`, the value of $`\mathrm{badDrop}(x)` is $`A`, which is 2×3, and the value of $`T(x)` is $`τ(A)`, which is 3×2. The shapes differ, so $`\mathrm{badDrop}(c)≈T(c)` does not hold for every $`c`. With a function that violates the assumption, the conclusion breaks too: for $`e=T(x)`, $`\mathrm{walk}\ \mathrm{badDrop}\ e=x` is not equivalent to $`T(x)`. The two defects violate different theorems, so they need different proofs.

```lean (name := unchanged)
def unchanged (e : Expr) : Expr := e

theorem unchanged_equiv (e : Expr) : unchanged e ≈ e := equiv_refl e

theorem unchanged_not_normal : ¬ NoPair (unchanged (.trans (.trans (.var "x")))) :=
  fun h => h.1
```

```lean (name := walk_trans_id)
theorem walk_trans_id (e : Expr) : walk Expr.trans e = e := by
  induction e with
  | lit m => rfl
  | var x => rfl
  | trans c ih => simp only [walk, ih]
  | add l r ihL ihR => simp only [walk, ihL, ihR]

theorem walk_trans_equiv (e : Expr) : walk Expr.trans e ≈ e :=
  walk_equiv Expr.trans (fun _ => equiv_refl _) e
```

```lean (name := badDrop)
def badDrop (c : Expr) : Expr := c
```

```lean (name := badDrop_law)
theorem badDrop_breaks_law : ¬ ∀ c, badDrop c ≈ .trans c := by
  intro h
  exact not_equiv_of_observe (ρ := ρA) (u := badDrop (.var "x")) (by decide)
    (h (.var "x"))

theorem walk_badDrop_unsound :
    ¬ walk badDrop (.trans (.var "x")) ≈ .trans (.var "x") :=
  not_equiv_of_observe (ρ := ρA) (u := walk badDrop (.trans (.var "x"))) (by decide)
```

```lean -show
#guard observe ρA (badDrop (.var "x")) == .ok ((2, 3), [[-2, -1, 0], [1, 2, 3]])
#guard observe ρA (.trans (.var "x")) == .ok ((3, 2), [[-2, 1], [-1, 2], [0, 3]])
```

```lean (name := badDrop_normal)
theorem badDrop_normal (e : Expr) : NoPair (walk badDrop e) := by
  induction e with
  | lit m => trivial
  | var x => trivial
  | trans c ih => exact ih
  | add l r ihL ihR => exact ⟨ihL, ihR⟩
```

`badDrop_normal` is an induction of the same form as Theorem 5.4, but in the transpose branch `badDrop` returns its argument unchanged, so the induction hypothesis is already the conclusion. The proof `fun h => h.1` of `unchanged_not_normal` uses directly that the first component of the assumption `h : NoPair (T (T x))` is `notTrans (T x)`, that is, `False`. The `not_equiv_of_observe` in `badDrop_breaks_law` is the tool of §4.1.

One more point is worth knowing. A defect that erases a single transpose goes unnoticed if the input is badly chosen. For the symmetric square matrix $`[[0,1],[1,2]]`, $`\mathrm{badDrop}(x)` and $`T(x)` are the same matrix. For the asymmetric square matrix $`[[0,1],[2,3]]`, $`T(x)=[[0,2],[1,3]]`, so the entries differ. For $`A`, which is 2×3, the shapes already differ. Finding a counterexample means knowing in which property a defect shows. Exercise [C05-SYMMETRY](chapter-05/index.html#C05-SYMMETRY) tests this directly on three concrete inputs.

```lean
def symmetric : Matrix := ⟨2, 2, fun i j => Int.ofNat (i.val + j.val)⟩
def asymmetric : Matrix := ⟨2, 2, fun i j => Int.ofNat (2 * i.val + j.val)⟩

#guard observe (inputs symmetric symmetric) (badDrop (.var "x")) ==
  observe (inputs symmetric symmetric) (.trans (.var "x"))
#guard observe (inputs asymmetric asymmetric) (badDrop (.var "x")) !=
  observe (inputs asymmetric asymmetric) (.trans (.var "x"))
#guard observe (inputs asymmetric asymmetric) (.trans (.var "x")) ==
  .ok ((2, 2), [[0, 2], [1, 3]])
```

Finally, we state one practical lemma: if $`\mathrm{NoPair}(e)` then $`\mathrm{opt}(e)=e`. That is, $`\mathrm{opt}` leaves an expression that has no pair untouched. The proof is a structural induction like that of Theorem 5.4; this chapter does not write it out and leaves it to the homework problem [C05-IDEMPOTENT](chapter-05/index.html#C05-IDEMPOTENT). Combining this lemma with Theorem 5.4 gives the idempotence of $`\mathrm{opt}`: $`\mathrm{opt}(e)` is $`\mathrm{NoPair}`, so $`\mathrm{opt}(\mathrm{opt}(e))=\mathrm{opt}(e)`.

# Limits and the next chapter
%%%
tag := "optimizer-limits"
%%%

$`≈` looks only at the final result. It says nothing about how many additions the computation performed, which matrices it built along the way, or where in memory the values were placed. So the conclusion of this chapter is not "$`\mathrm{opt}(e)` is faster". We may expect that removing double transposes usually reduces the computation, but proving that claim would need a separate cost model. The $`\mathrm{NoPair}` of Theorem 5.4 also guarantees only that no adjacent pair remains; it says nothing about the minimal number of transposes. For example, $`T(x)+T(y)` has two transposes, yet the rules of this chapter stop at it. The direct reason they stop is that there is no adjacent pair. Indeed, $`\mathrm{opt}(T(x)+T(y))` equals its input. Reducing it to $`T(x+y)`, with a single transpose, is a separate matter. The third statement of §4.6.1 shows that the two expressions are not equivalent, so a distribution rule cannot be added as a sound rule the way the pair-erasure rule was.

```lean
example : opt distLeft = distLeft := rfl
```

Let us also be clear about what this chapter does not cover. The first is confluence and termination of general rewriting systems. Already for $`T(T(x))+T(T(y))` the results after one step split into two. For this expression both paths reach $`x+y` after two steps, but that is a fact that happens to hold for this one rule. Confluence, the property that diverging paths always meet again, needs a proof in general, and Baader and Nipkow's _Term Rewriting and All That_ covers the methods. Termination of this rule is easy: Pair removes two nodes, so the number of rule uses cannot exceed the size of the expression. Proofs of the general theorems, however, are beyond the scope of this course. The second is generalizing contexts. The context $`C` of this chapter has only one hole. This book needs neither contexts with two holes nor contexts that also change the environment.

Finally, let us connect to the next chapter. Imagine that a machine reading one cell at a time runs the folded expression $`x+⟨B⟩`. To perform the addition at the root it needs the value of $`x` and $`B` at the same time. But the machine reads its instructions one line at a time, so after reading $`x` it must keep the value of $`x` somewhere while it reads $`B`. Chapter 6 makes that storage place the machine's stack and sets up the rules by which instructions read and write values on the stack. Theorem 5.2, which this chapter leaves behind, takes one step in the proof of Theorem 7.3 in Chapter 7: running the code of an optimized expression keeps the value and the first error of the source.

# Lean constructs introduced in this chapter
%%%
tag := "constructs-optimizer"
%%%

We list only names and one-line descriptions. Constructs used in the earlier chapters are not explained again.

:::table +header
*
  * Kind
  * Name
  * One-line description
*
  * declaration
  * recursive definition of a `Prop` value
  * Defines a proposition by pattern matching (`NoPair`, `notTrans`), using `True`, `False` and `∧`.
:::

Some places use the tools of the earlier chapters more widely. The `∧` evidence and the projections of Chapter 3 serve in this chapter as evidence for recursive `Prop` definitions (`⟨True.intro, h⟩`, `h.1`, `h.2`).

The last command checks which axioms the two central theorems of this chapter rely on. The two lines below correspond to the corollary of Theorem 5.2 and to Theorem 5.4.

```lean (name := axioms)
#print axioms opt_equiv
#print axioms opt_normal
```

```leanOutput axioms
'Chapter05.opt_equiv' depends on axioms: [propext]
```

```leanOutput axioms
'Chapter05.opt_normal' depends on axioms: [propext]
```

The output reports that `opt_equiv` and `opt_normal` rely only on `propext`, a standard axiom of the Lean core (it comes from propositional extensionality). If a `sorry` remained in a proof, `sorryAx` would appear in this list.

The practice problems of this chapter are in the [Exercises](chapter-05/index.html#ch05-exercises) and [Homework](chapter-05/index.html#ch05-homework) sections.

# Exercises
%%%
tag := "ch05-exercises"
number := false
%%%

These are hand calculations, counterexamples and short Lean proofs that use the definitions of the main text directly. Write on paper first, before you solve them in Lean. Copying a starter file and running the checker work as described at the head of the [Chapter 1 exercises](chapter-01/index.html#ch01-exercises).

## C05-APPLY · Applying the rules by hand
%%%
tag := "C05-APPLY"
%%%

Apply the rules and $`\mathrm{opt}` by hand to the fourfold transpose $`T(T(T(T(x))))` and to $`T(x)+T(⟨B⟩)`. First work out on paper the expression that $`\mathrm{opt}` returns, then check that Lean gives the same answer. The starter file defines the two expressions as `four` and `mixed`.

1. Which expression is `opt four`? Are both pairs gone? Write the answer in `ex1aAnswer` and prove `ex1a`.
1. Write a sequence of rule uses from `four` to $`x`. It uses the rules twice (`ex1b`).
1. `mixed` has no pair to erase. Check this with `NoPair` (`ex1c`) and show `opt mixed = mixed` (`ex1d`).

```
cp -n exercises/05/C05-APPLY.lean MyC05Apply.lean
python3 check_exercise.py C05-APPLY MyC05Apply.lean
```

[Solution](chapter-05/index.html#sol-C05-APPLY)

:::disclosure
Hint · Fold from the inside out

$`\mathrm{opt}` folds the children first. Starting from the innermost $`T(x)`, apply $`\mathrm{cancelPair}` once per layer and write the steps in a table.
:::

## C05-SYMMETRY · Symmetric and asymmetric
%%%
tag := "C05-SYMMETRY"
%%%

1. Choose a square matrix `blindM` for which `badDrop` applied to $`x` looks the same as $`T(x)`, and a square matrix `sharpM` for which they differ in the entries (`ex4a_blind`, `ex4a_sharp`).
1. Reproduce the third statement of §4.6.1 on other inputs. Choose `xs` and `ys` so that, with `xs` put in $`x` and `ys` put in $`y`, $`T(x)+T(y)` and $`T(x+y)` fail with different pairs of shapes (`ex4b`). The two shapes must not both be square. Find the reason in §4.6.1 and write it down.

```
cp -n exercises/05/C05-SYMMETRY.lean MyC05Symmetry.lean
python3 check_exercise.py C05-SYMMETRY MyC05Symmetry.lean
```

[Solution](chapter-05/index.html#sol-C05-SYMMETRY)

:::disclosure
Hint 1 · Symmetric about the diagonal

For a square matrix $`m` to satisfy $`τ(m)=m`, every coordinate must have $`m[i,j]=m[j,i]`. In `sharpM`, put different numbers at $`(0,1)` and $`(1,0)`.
:::

:::disclosure
Hint 2 · The row with different errors

Look at the row of the table in §4.6.1 where the two expressions give different errors. What shapes do the two inputs of that row have?
:::

# Homework
%%%
tag := "ch05-homework"
number := false
%%%

These problems extend the language and the rules. Copying a starter file and checking it work as in the exercises.

The homework problem [C05-SCALE](chapter-05/index.html#C05-SCALE) and the homework of Chapter 7 share a traversal over `SExpr`, the extended language of Chapter 2. `SExpr` adds the scalar multiple $`a·e` with an integer factor $`a`, and the three definitions below are $`\mathrm{walk}`, $`\mathrm{cancelPair}` and $`\mathrm{opt}` with one more branch for the scalar multiple. That branch folds only the child and keeps the factor.

```lean
def swalk (f : SExpr → SExpr) : SExpr → SExpr
  | .lit m => .lit m
  | .var x => .var x
  | .trans e => f (swalk f e)
  | .add l r => .add (swalk f l) (swalk f r)
  | .scale a e => .scale a (swalk f e)

def scancel : SExpr → SExpr
  | .trans d => d
  | c => .trans c

def sopt (e : SExpr) : SExpr := swalk scancel e
```

## C05-LITERAL · Folding literals
%%%
tag := "C05-LITERAL"
%%%

Add the rule $`T(⟨m⟩)⟶⟨τ(m)⟩`. The new judgment `Rewrites₂` is the four rules of `Rewrites` plus `lit`.

1. Prove the new case of Theorem 4.5 (the `lit` branch of `Rewrites₂.sound`).
1. Reuse `walk_equiv` from the main text to obtain preservation for `walk foldLiteral`, the traversal that also folds literals. In the case split of `foldLiteral_equiv`, find the child for which the assumption `∀ c, f c ≈ T(c)` of `walk_equiv` first needs a new proof.
1. $`\mathrm{opt}` does nothing to $`T(⟨B⟩)`, but `walk foldLiteral` computes it. Write the result in `foldedB` (`foldedB_spec`).

```
cp -n exercises/05/C05-LITERAL.lean MyC05Literal.lean
python3 check_exercise.py C05-LITERAL MyC05Literal.lean
```

[Solution](chapter-05/index.html#sol-C05-LITERAL)

:::disclosure
Hint · Transposing a single literal

Unfold `eval ρ (.trans (.lit m))` and `eval ρ (.lit (transpose m))` separately. Both are the same `Except.ok` value.
:::

## C05-IDEMPOTENT · Fixed points and idempotence
%%%
tag := "C05-IDEMPOTENT"
%%%

Prove the practical lemma stated at the end of §5.2, and combine it with Theorem 5.4 to obtain idempotence.

1. If $`\mathrm{NoPair}(e)` then $`\mathrm{opt}(e)=e` (`opt_fixed`).
1. From this fact and Theorem 5.4, obtain $`\mathrm{opt}(\mathrm{opt}(e))=\mathrm{opt}(e)` (`opt_idem`).

```
cp -n exercises/05/C05-IDEMPOTENT.lean MyC05Idempotent.lean
python3 check_exercise.py C05-IDEMPOTENT MyC05Idempotent.lean
```

[Solution](chapter-05/index.html#sol-C05-IDEMPOTENT)

:::disclosure
Hint · The transpose branch

Unfold `opt` with `simp only [opt, walk] at *` and use the induction hypothesis; the goal becomes `cancelPair c = .trans c`. Since `h.1` says that $`c` does not start with a transpose, split with `cases c`.
:::

## C05-REACH · `opt e` is reachable by the rules
%%%
tag := "C05-REACH"
%%%

`Steps` is zero or more uses of `Rewrites`. The starter file gives three lemmas, `steps_append`, `steps_congrT` and `steps_congrAdd`. Use them to prove that $`\mathrm{opt}(e)` is obtained from $`e` by finitely many rule uses (`opt_steps`). This is an advanced problem.

```
cp -n exercises/05/C05-REACH.lean MyC05Reach.lean
python3 check_exercise.py C05-REACH MyC05Reach.lean
```

[Solution](chapter-05/index.html#sol-C05-REACH)

:::disclosure
Hint · The transpose branch in two stages

First move the induction hypothesis inside the transpose to get $`T(c)⟶^{*}T(\mathrm{opt}(c))`. Then split with `cases hc : opt c` into the case where $`\mathrm{cancelPair}` erases a pair and the case where it puts the $`T` back.
:::

## C05-SCALE · Scalar multiples
%%%
tag := "C05-SCALE"
%%%

This problem is for readers who continue the scalar strand. The scalar language `SExpr` and its evaluation `seval` are defined in Chapter 2, and the matrix operation `scaleMatrix` in Chapter 1. This problem uses the shared definitions `swalk` and `scancel` above.

1. Prove the new case of `swalk_value`.
1. Complete the `scale` clause of `SNoPair`. Consider whether the rule Pair applies when a `scale` sits between the $`T` of $`T(a·e)` and $`e`. Once you have decided the clause, prove the new case of `sopt_normal` and `scale_not_normal`.
1. In an environment where the shape of $`x` is 2×3, $`0·(x+⟨B⟩)` gives the 2×3 zero matrix `Z23`, so it has the same value as the constant `⟨Z23⟩` (check this by hand with $`A` and $`B`). For $`x=D`, however, they differ. Prove the latter (`zero_const_not_equiv`).

```
cp -n exercises/05/C05-SCALE.lean MyC05Scale.lean
python3 check_exercise.py C05-SCALE MyC05Scale.lean
```

[Solution](chapter-05/index.html#sol-C05-SCALE)

:::disclosure
Hint · One environment is enough

Apply the assumption `h` to `ρD`. The equation saying that the left expression gives an error is proved by `rfl`; rewriting with it leaves an assumption that equates an error with an `ok` value.
:::

# Solutions
%%%
tag := "ch05-solutions"
number := false
%%%

## C05-APPLY · Applying the rules by hand
%%%
tag := "sol-C05-APPLY"
%%%

$`\mathrm{opt}` folds from the inside out: $`\mathrm{cancelPair}(x)=T(x)`, above it $`\mathrm{cancelPair}(T(x))=x`, then $`T(x)` again, and finally $`x`. Four layers are two pairs, so both disappear and $`x` remains. As a sequence of rule uses, apply Pair twice at the root. The first step, with $`d=T(T(x))`, reduces four layers to two, and the second step uses $`d=x`.

The two transposes of $`T(x)+T(⟨B⟩)` each sit, one layer deep, on the leaves $`x` and $`⟨B⟩`. The transpose clause of `NoPair` says "the child does not start with a transpose", and the two children are a variable and a literal. So $`\mathrm{cancelPair}` puts the $`T` back both times and `opt mixed = mixed`. An expression with single transposes scattered about, such as $`T(x)+T(y)`, is not reduced by the rules of this chapter.

```lean -keep
def four : Expr := .trans (.trans (.trans (.trans (.var "x"))))
def mixed : Expr := .add (.trans (.var "x")) (.trans (.lit B))

def ex1aAnswer : Expr := .var "x"

theorem ex1a : opt four = ex1aAnswer := by rfl

theorem ex1b : Steps four (.var "x") :=
  .step (.pair _) (.step (.pair _) (.refl _))

theorem ex1c : NoPair mixed :=
  ⟨⟨True.intro, True.intro⟩, True.intro, True.intro⟩

theorem ex1d : opt mixed = mixed := by rfl
```

## C05-SYMMETRY · Symmetric and asymmetric
%%%
tag := "sol-C05-SYMMETRY"
%%%

For the symmetric matrix $`[[0,1],[1,2]]`, $`\mathrm{badDrop}(x)` and $`T(x)` are the same. For the asymmetric $`[[0,1],[2,3]]`, $`T(x)=[[0,2],[1,3]]`, so the entries differ. Comparing only the shape 2×2 would never reveal this defect.

If `xs` is $`B` (2×3) and `ys` is $`D` (3×1), then $`T(x)+T(y)` gives $`\mathrm{mismatch}(3×2,\,1×3)` and $`T(x+y)` gives $`\mathrm{mismatch}(2×3,\,3×1)`. The two expressions keep the left-right order of the operands, and only the rows and columns of each shape are swapped. If both inputs are square, then $`(r,r)` and $`(s,s)` stay the same when rows and columns are swapped, so the two expressions give the same error. For example, for 2×2 and 3×3 both give $`\mathrm{mismatch}(2×2,\,3×3)`.

```lean -keep
def blindM : Matrix := ⟨2, 2, fun i j => Int.ofNat (i.val + j.val)⟩
def sharpM : Matrix := ⟨2, 2, fun i j => Int.ofNat (2 * i.val + j.val)⟩

theorem ex4a_blind :
    observe (inputs blindM blindM) (badDrop (.var "x")) =
      observe (inputs blindM blindM) (.trans (.var "x")) := by decide

theorem ex4a_sharp :
    observe (inputs sharpM sharpM) (badDrop (.var "x")) ≠
      observe (inputs sharpM sharpM) (.trans (.var "x")) := by decide

def xs : Matrix := B
def ys : Matrix := D

theorem ex4b :
    observe (inputs xs ys) distLeft ≠ observe (inputs xs ys) distRight := by decide
```

## C05-LITERAL · Folding literals
%%%
tag := "sol-C05-LITERAL"
%%%

`walk_equiv` demands only the assumption `∀ c, f c ≈ T(c)`. When `foldLiteral` replaces $`\mathrm{cancelPair}`, the proofs for a transpose child and for the remaining children stay the same, and only a literal child brings a new obligation. The result of $`T(⟨m⟩)` is $`\mathrm{ok}(τ(m))`, and so is the result of $`⟨τ(m)⟩`, so the proof is `rfl`. Soundness of the new rule `lit` is the same one line. The induction of `walk_equiv` itself is not repeated. `foldedB` is $`⟨τ(B)⟩`, and $`τ(B)` is the 3×2 matrix with every entry 1.

```lean -keep
inductive Rewrites₂ : Expr → Expr → Prop where
  | pair (d : Expr) : Rewrites₂ (.trans (.trans d)) d
  | lit (m : Matrix) : Rewrites₂ (.trans (.lit m)) (.lit (transpose m))
  | inT {u v : Expr} : Rewrites₂ u v → Rewrites₂ (.trans u) (.trans v)
  | inL {u v : Expr} (r : Expr) : Rewrites₂ u v → Rewrites₂ (.add u r) (.add v r)
  | inR (l : Expr) {u v : Expr} : Rewrites₂ u v → Rewrites₂ (.add l u) (.add l v)

theorem Rewrites₂.sound {u v : Expr} (h : Rewrites₂ u v) : u ≈ v := by
  induction h with
  | pair d => exact trans_trans d
  | lit m => intro ρ; rfl
  | inT _ ih => exact congr_trans ih
  | inL r _ ih => exact congr_addL r ih
  | inR l _ ih => exact congr_addR l ih

def foldLiteral : Expr → Expr
  | .lit m => .lit (transpose m)
  | .trans d => d
  | c => .trans c

theorem foldLiteral_equiv (c : Expr) : foldLiteral c ≈ .trans c := by
  cases c with
  | lit m => intro ρ; rfl
  | trans d => exact equiv_symm (trans_trans d)
  | var x => exact equiv_refl _
  | add l r => exact equiv_refl _

theorem foldLiteral_walk (e : Expr) : walk foldLiteral e ≈ e :=
  walk_equiv foldLiteral foldLiteral_equiv e

def foldedB : Expr := .lit (transpose B)

theorem foldedB_spec : walk foldLiteral (.trans (.lit B)) = foldedB := rfl
```

## C05-IDEMPOTENT · Fixed points and idempotence
%%%
tag := "sol-C05-IDEMPOTENT"
%%%

On a `NoPair` expression, $`\mathrm{cancelPair}` only puts transposes back. The transpose branch shows that the child is not a transpose (`h.1`) and so leaves the $`T` in place, and the addition branch uses the two induction hypotheses. Hence $`\mathrm{opt}(e)` is `NoPair` by Theorem 5.4, and applying $`\mathrm{opt}` once more does not change it.

```lean -keep
theorem opt_fixed (e : Expr) (h : NoPair e) : opt e = e := by
  induction e with
  | lit m => rfl
  | var x => rfl
  | add l r ihL ihR =>
    simp only [opt, walk] at *
    rw [ihL h.1, ihR h.2]
  | trans c ih =>
    simp only [opt, walk] at *
    rw [ih h.2]
    cases c with
    | trans d => exact h.1.elim
    | lit m => rfl
    | var x => rfl
    | add l r => rfl

theorem opt_idem (e : Expr) : opt (opt e) = opt e := opt_fixed (opt e) (opt_normal e)
```

## C05-REACH · `opt e` is reachable by the rules
%%%
tag := "sol-C05-REACH"
%%%

If $`\mathrm{opt}(c)` is $`T(d)`, then $`T(\mathrm{opt}(c))=T(T(d))` becomes $`d` by one rule use (`pair`). This is right because $`\mathrm{cancelPair}(\mathrm{opt}(c))=d`. In the other cases $`\mathrm{cancelPair}` puts the $`T` back, so there are zero steps. An addition rewrites the left and then the right.

```lean -keep
theorem steps_append {u v w : Expr} (h₁ : Steps u v) (h₂ : Steps v w) : Steps u w := by
  induction h₁ with
  | refl _ => exact h₂
  | step r _ ih => exact .step r (ih h₂)

theorem steps_congrT {u v : Expr} (h : Steps u v) : Steps (.trans u) (.trans v) := by
  induction h with
  | refl _ => exact .refl _
  | step r _ ih => exact .step (.inT r) ih

theorem steps_congrAdd {l l' r r' : Expr} (hl : Steps l l') (hr : Steps r r') :
    Steps (.add l r) (.add l' r') := by
  have left : ∀ {a b : Expr}, Steps a b → Steps (.add a r) (.add b r) := by
    intro a b h
    induction h with
    | refl _ => exact .refl _
    | step s _ ih => exact .step (.inL r s) ih
  have right : ∀ {a b : Expr}, Steps a b → Steps (.add l' a) (.add l' b) := by
    intro a b h
    induction h with
    | refl _ => exact .refl _
    | step s _ ih => exact .step (.inR l' s) ih
  exact steps_append (left hl) (right hr)

theorem opt_steps (e : Expr) : Steps e (opt e) := by
  induction e with
  | lit m => exact .refl _
  | var x => exact .refl _
  | trans c ih =>
    have h₁ : Steps (.trans c) (.trans (opt c)) := steps_congrT ih
    have h₂ : Steps (.trans (opt c)) (cancelPair (opt c)) := by
      cases hc : opt c with
      | trans d => exact .step (.pair d) (.refl _)
      | lit m => exact .refl _
      | var x => exact .refl _
      | add l r => exact .refl _
    exact steps_append h₁ h₂
  | add l r ihL ihR => exact steps_congrAdd ihL ihR
```

## C05-SCALE · Scalar multiples
%%%
tag := "sol-C05-SCALE"
%%%

If a `scale` sits between a $`T` and the expression below it, the two $`T`s of $`T(a·T(e))` are not neighbors, so Pair does not apply. Therefore `SNoPair (a·e)` is `SNoPair e`, and $`a·T(T(x))` is not `SNoPair`. $`T(a·T(x))` means the same as $`a·x`, but the rules of this chapter cannot erase it.

For $`x=D`, $`x+⟨B⟩` fails with $`\mathrm{mismatch}(3×1,\,2×3)`, and $`0·e` reports the same error. The constant `⟨Z23⟩` succeeds, so an optimization that replaces $`0·e` by a constant erases an error. In every environment where the shape of $`x` is 2×3 (including $`A` and $`B`), $`x+⟨B⟩` succeeds and $`0·(x+⟨B⟩)` gives the 2×3 zero matrix `Z23`, the same value. So this candidate is right on inputs where the expression succeeds and goes wrong only on inputs where it fails. One environment, $`ρ_D`, is enough to show the discrepancy.

```lean -keep
def SEquiv (u v : SExpr) : Prop := ∀ ρ, seval ρ u = seval ρ v

theorem swalk_value {ρ : Env} (f : SExpr → SExpr)
    (law : ∀ c, seval ρ (f c) = (seval ρ c).map transpose) (e : SExpr) :
    seval ρ (swalk f e) = seval ρ e := by
  induction e with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    change seval ρ (f (swalk f c)) = (seval ρ c).map transpose
    rw [law, ih]
  | add l r ihL ihR =>
    simp only [swalk, seval]
    rw [ihL, ihR]
  | scale a c ih => simp only [swalk, seval]; rw [ih]

def SNoPair : SExpr → Prop
  | .lit _ | .var _ => True
  | .add l r => SNoPair l ∧ SNoPair r
  | .trans (.trans _) => False
  | .trans e => SNoPair e
  | .scale _ e => SNoPair e

theorem scancel_normal (c : SExpr) (h : SNoPair c) : SNoPair (scancel c) := by
  cases c with
  | trans d =>
    cases d with
    | trans d' => exact h.elim
    | lit m => exact h
    | var x => exact h
    | add l r => exact h
    | scale a e => exact h
  | lit m => exact h
  | var x => exact h
  | add l r => exact h
  | scale a e => exact h

theorem sopt_normal (e : SExpr) : SNoPair (swalk scancel e) := by
  induction e with
  | lit m => trivial
  | var x => trivial
  | trans c ih => exact scancel_normal _ ih
  | add l r ihL ihR => exact ⟨ihL, ihR⟩
  | scale a c ih => exact ih

theorem scale_not_normal : ¬ SNoPair (.scale 2 (.trans (.trans (.var "x")))) :=
  fun h => h

def Z23 : Matrix := ⟨2, 3, fun _ _ => 0⟩

theorem zero_const_not_equiv :
    ¬ SEquiv (.scale 0 (.add (.var "x") (.lit B))) (.lit Z23) := by
  intro h
  have e1 : seval ρD (.scale 0 (.add (.var "x") (.lit B))) =
      .error (.shapeMismatch (3, 1) (2, 3)) := rfl
  have h2 := h ρD
  rw [e1] at h2
  cases h2
```

```lean -show
end Chapter05
```
