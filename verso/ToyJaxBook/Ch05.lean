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
*In this chapter.* Turn the rewrite rules into one function that visits an expression once, prove that it keeps the value and the first error, and prove that no two adjacent transposes are left in its output.

*Prerequisites.* Chapters 2 and 4.

*Next.* Chapter 6 introduces the stack machine and the instruction sequences that the compiler will produce.
:::

*Lean 4* · [The Lean file of this chapter](lean/Ch05.html) · [All Lean sources](lean/index.html) · Module `Chapter05` · 7 exercises & homework (`C05-APPLY`–`C05-TERMINATE`)

:::keyTerms
Term :: Symbol / Lean :: Meaning :: First use
Traversal :: `walk f e` :: Bottom-up tree recursion normalizing children before applying `f` at `.trans` :: §5.1–5.2
Local rewrite :: `cancelPair` :: Strips one outer transpose when the normalized child is `.trans d`, else wraps `.trans` :: §5.1
Optimizer :: $`\mathrm{opt}(e)`, `opt` :: `walk cancelPair`: single-pass double-transpose eliminator :: §5.1
Normal form :: `NoPair e` :: Recursive structural invariant asserting that no subexpression has form `T(T(_))` :: §5.3
Idempotence :: `opt (opt e) = opt e` :: Running the optimizer a second time leaves its normal-form output unchanged :: §5.3, `C05-IDEMPOTENT`
:::

A real optimizer cannot wait for someone to choose where a rule applies. It is a program that visits the expression in a fixed order and decides at each place what to do, and nobody checks its output by hand.

*Can one traversal erase every pair of transposes and keep the result?*

If the rules of Chapter 4 are an idealized optimizer, the function of this chapter is that optimizer written as a program. We define it as a traversal, prove that it keeps the value and the first error in every environment (Theorem 5.3), and prove that no pair of adjacent transposes remains in its output (Theorem 5.5).

:::figureDiagram "ch05-bottom-up-opt"
Bottom-up normalization via `opt = walk cancelPair` achieving both semantic equivalence (`opt_equiv`) and `NoPair` normal form (`opt_normal`).
:::

:::table +header
*
  * Aspect
  * Single-step rewrite (`Rewrites`, Ch 4)
  * Bottom-up optimizer pass (`opt = walk cancelPair`, Ch 5)
*
  * Lean representation
  * Nondeterministic relation `Expr → Expr → Prop`
  * Executable total function `Expr → Expr`
*
  * Choice of position
  * Any one redex `T(T(d))` anywhere in the tree
  * Fixed children-first postorder traversal visiting every node once
*
  * Soundness guarantee
  * `Rewrites.sound : u ⟶ v → u ≈ v`
  * `opt_equiv : opt e ≈ e` (via parameterized `walk_equiv`)
*
  * Completeness of simplification
  * One step may leave other pairs (or create a new adjacent pair!)
  * `opt_normal : NoPair (opt e)` guarantees zero remaining `T(T(_))` subtrees
:::

The chapter uses the following results.

:::table +header
*
  * Number
  * Statement
  * Lean name
*
  * Definition 4.1
  * $`u≈v` when $`\mathrm{eval}\ ρ\ u=\mathrm{eval}\ ρ\ v` in every environment $`ρ`; the relation is reflexive, symmetric and transitive.
  * `Equiv`, `equiv_refl`, `equiv_symm`, `equiv_trans`
*
  * §4.1
  * If the observations of $`u` and $`v` differ in one environment $`ρ`, then $`u≈v` is false.
  * `not_equiv_of_observe`
*
  * Definitions 4.2 and 4.8
  * One rewrite step erases one pair $`T(T(d))` at one place; `Steps` is zero or more steps.
  * `Rewrites`, `Steps`
*
  * Lemma 4.3
  * $`T(T(d))≈d`.
  * `trans_trans`
:::

```lean -show
namespace Chapter05

open Chapter01 (Matrix shape transpose transpose_twice sample column view toRows)
open Chapter01 (scaleMatrix)
open Chapter02 (Expr Env eval inputs observe Observation EvalError SExpr seval)
open Chapter04
```

The running example is that of Chapter 4. In $`ρ_A` the expression $`E=T(T(x+⟨B⟩))` gives $`\mathrm{ok}(S)` with $`S=A+B`, and in $`ρ_D` it gives $`\mathrm{error}(\mathrm{mismatch}(3×1,\,2×3))`. In Lean, $`E` is `bigE` and $`x+⟨B⟩` is `sumExpr`.

# One traversal that erases every pair
%%%
tag := "opt-traversal"
%%%

The rules do not say which pair to erase. A function must choose. The simplest choice visits the expression once, from the leaves up. At each transpose it first handles the child, and then decides what to do with the one layer of $`T` above it. We split the definition into the traversal itself and the decision at one transpose, so that the decision can be exchanged.

*Definition 5.1 (Traversal and optimization).* For a function $`f` from expressions to expressions, $`\mathrm{walk}\ f` leaves literals and variables as they are and applies itself to the two operands of an addition. At a transpose $`T(c)` it first computes $`c'=\mathrm{walk}\ f\ c` and then returns $`f(c')`. The local function $`\mathrm{cancelPair}` returns $`d` if its argument is $`T(d)`, and puts a $`T` around any other argument. The optimizer is $`\mathrm{opt}=\mathrm{walk}\ \mathrm{cancelPair}`.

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

`walk` takes a function as its first argument. Its type `(f : Expr → Expr)` says that `f` maps expressions to expressions; the traversal does not care which function it is. `cancelPair` receives the child after the traversal has already processed it. If that child starts with $`T`, the new $`T` above it would form a pair, so both disappear. Otherwise the $`T` is put back. The table processes four expressions from the inside out.

:::table +header
*
  * Expression
  * Steps of $`\mathrm{opt}`, innermost first
  * Result
*
  * $`T(x)`
  * $`\mathrm{cancelPair}(x)=T(x)`
  * $`T(x)`
*
  * $`T(T(x))`
  * $`T(x)`, then $`\mathrm{cancelPair}(T(x))=x`
  * $`x`
*
  * $`T(T(T(x)))`
  * $`T(x)`, then $`x`, then $`\mathrm{cancelPair}(x)=T(x)`
  * $`T(x)`
*
  * $`E=T(T(x+⟨B⟩))`
  * $`x+⟨B⟩`, then $`T(x+⟨B⟩)`, then $`\mathrm{cancelPair}(T(x+⟨B⟩))=x+⟨B⟩`
  * $`x+⟨B⟩`
:::

For $`E`, the addition keeps its two leaves. At the inner transpose the child $`x+⟨B⟩` is an addition, so $`T` is put back. At the outer transpose the child starts with $`T`, so the pair is erased. Lean computes the four rows by `rfl`.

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

For $`T(T(T(x)))` the rules of Chapter 4 give $`T(x)` whichever pair is erased, and the function gives the same. That $`\mathrm{opt}(e)` can always be reached from $`e` by rewrite steps is a separate fact, proved in the exercise [C05-REACH](chapter-05/index.html#C05-REACH). The two theorems of this chapter speak about $`\mathrm{opt}` directly: it keeps the result, and its output has no pair.

# From a local law to preservation
%%%
tag := "local-law"
%%%

When $`\mathrm{walk}` calls $`f`, the child has already been processed, and nothing is known about its form. So the condition on $`f` must hold for _every_ child. We call it the *local law*: $`f(c)` must stand in for $`T(c)`, that is, $`f(c)≈T(c)` for every expression $`c`. The traversal then lifts the law from one node to the whole tree. Lean proves the lifting first in one environment, which is why the lemma below has two parts.

*Lemma 5.2 (Local law).* (a) $`\mathrm{cancelPair}(c)≈T(c)` for every expression $`c`. (b) Let $`ρ` be an environment, and let $`f` satisfy $`\mathrm{eval}\ ρ\ (f(c))=\mathrm{eval}\ ρ\ (T(c))` for every $`c`. Then $`\mathrm{eval}\ ρ\ (\mathrm{walk}\ f\ e)=\mathrm{eval}\ ρ\ e` for every expression $`e`.

_Proof._ (a) If $`c=T(d)`, then $`\mathrm{cancelPair}(c)=d`, and Lemma 4.3 with symmetry gives $`d≈T(T(d))=T(c)`. Otherwise $`\mathrm{cancelPair}(c)=T(c)`, and reflexivity applies.

(b) We use structural induction on $`e` (§2.5): prove the claim for the leaves, and for $`T(c)` and $`l+r` assuming it for the children.

_Case leaf._ $`\mathrm{walk}` returns the leaf unchanged.

_Case $`e=T(c)`._ The induction hypothesis is $`\mathrm{eval}\ ρ\ (\mathrm{walk}\ f\ c)=\mathrm{eval}\ ρ\ c`. The local law at the child $`\mathrm{walk}\ f\ c` gives the first step below, and the induction hypothesis inside the transpose gives the second, because the result of a transpose depends only on the result of its child.

$$`\begin{aligned}\mathrm{eval}\ ρ\ (\mathrm{walk}\ f\ (T(c)))&=\mathrm{eval}\ ρ\ (f(\mathrm{walk}\ f\ c))\\&=\mathrm{eval}\ ρ\ (T(\mathrm{walk}\ f\ c))\\&=\mathrm{eval}\ ρ\ (T(c))\end{aligned}`

_Case $`e=l+r`._ $`\mathrm{walk}\ f\ (l+r)=(\mathrm{walk}\ f\ l)+(\mathrm{walk}\ f\ r)`. The two induction hypotheses replace the result of each operand by the result of $`l` and of $`r`. □

*Theorem 5.3 (Preservation).* If $`f(c)≈T(c)` for every expression $`c`, then $`\mathrm{walk}\ f\ e≈e` for every expression $`e`. In particular $`\mathrm{opt}(e)≈e`.

_Proof._ Fix an environment $`ρ`. The assumption gives the local law of Lemma 5.2 (b) in $`ρ`, so $`\mathrm{walk}\ f\ e` and $`e` have the same result in $`ρ`. Since $`ρ` was arbitrary, $`\mathrm{walk}\ f\ e≈e`. For $`f=\mathrm{cancelPair}`, Lemma 5.2 (a) is the assumption. □

On the running example, $`\mathrm{opt}(E)=x+⟨B⟩`, so the theorem gives $`E≈x+⟨B⟩`: both give $`S` in $`ρ_A` and $`\mathrm{mismatch}(3×1,\,2×3)` in $`ρ_D`, and the same holds in every other environment.

The Lean proof of (b) is `walk_value`. It splits into the four constructors with `induction e with`. The two leaf cases are `rfl`, and the addition case unfolds both sides with `simp only [walk, eval]` and rewrites with `ihL` and `ihR`. The transpose case needs two rewrites. The table shows its goal after each tactic; the hypotheses `law` and `ih` stay the same throughout.

:::table +header
*
  * Tactic
  * Goal afterwards
*
  * (start of the case `trans c ih`)
  * `⊢ eval ρ (walk f c.trans) = eval ρ c.trans`
*
  * `change eval ρ (f (walk f c)) = (eval ρ c).map transpose`
  * `⊢ eval ρ (f (walk f c)) = Except.map transpose (eval ρ c)`
*
  * `rw [law]`
  * `⊢ Except.map transpose (eval ρ (walk f c)) = Except.map transpose (eval ρ c)`
*
  * `rw [ih]`
  * Both sides are now equal, and `rw` closes the goal with `rfl`.
:::

Here `law : ∀ c, eval ρ (f c) = Except.map transpose (eval ρ c)` and `ih : eval ρ (walk f c) = eval ρ c`. The right side of the law is `eval ρ (.trans c)` unfolded, since `eval` maps a transpose to `.map transpose` of the child's result (Definition 2.4).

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

Both steps of the table can go wrong. `rw` does not unfold definitions, so without `change` the pattern `eval ρ (f ?c)` of `law` does not occur in the goal. The order matters too: after `change`, the goal contains `walk f c` only as the argument of `f`, so `rw [ih]` finds no `eval ρ (walk f c)` until `law` has been used. `fail_if_success` runs a tactic and succeeds only if that tactic fails, so the fragment below records both failures.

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

Part (a) is `cancelPair_equiv`. The second clause of `cancelPair` covers every child that is not a transpose, so the proof splits into the four constructors with `cases c` before `cancelPair c` can compute. Theorem 5.3 is `walk_equiv`. Its goal `walk f e ≈ e` starts with `∀ ρ` by Definition 4.1, so the proof is a function `fun ρ => …` that applies `walk_value` in each environment. Using `walk_value f _ e` directly would be a type mismatch, because it proves an equation for one environment, not for all. `law c ρ` is the local law in $`ρ`, because `eval ρ (.trans c)` and `(eval ρ c).map transpose` are equal by definition.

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

The structure is the one of the whole chapter: a law for one node, lifted by the traversal to the whole tree, and then to the optimizer. Chapter 7 uses `opt_equiv` to show that compiling the optimized expression keeps the result of the original.

When moving from Chapter 4's single-step rewrites to a multi-stage compiler pass, two invariants work together in `walk_value` and `walk_equiv`. First, the *environment* $`ρ` is threaded unchanged into every recursive call because expressions have no state mutation. That is why `walk_value` fixes a single $`ρ` during *structural induction* and `walk_equiv` quantifies `∀ ρ` only once at the outside. Second, `walk` calls `f` on the *already-rewritten* intermediate *expression tree* $`c'=\mathrm{walk}\ f\ c`, not on the original source child $`c`. On $`T(⟨B⟩+T(T(x)))`, the original child of the outer *transpose* is $`⟨B⟩+T(T(x))`, yet `cancelPair` receives the newly synthesized tree $`⟨B⟩+x`. Quantifying `law` over *every* expression $`c` ensures that `law` covers every intermediate tree that earlier recursive calls can synthesize.

# Normal form: no pair remains
%%%
tag := "no-pair"
%%%

Theorem 5.3 does not say that the pairs are gone. A transformation that returns its input unchanged satisfies the same conclusion. "No pair remains" is a property of the output's structure, so it needs its own definition and its own proof.

The property is that nowhere in the output does a transpose sit directly on a transpose. It concerns _every_ subtree. At its root $`⟨B⟩+T(T(x))` is an addition, yet its right operand holds a pair. So the definition recurses along the expression.

*Definition 5.4 (No pair).* $`\mathrm{NoPair}(e)` is the proposition defined by recursion on $`e`. It is true for literals and variables. For $`l+r` it is $`\mathrm{NoPair}(l)∧\mathrm{NoPair}(r)`. For $`T(c)` it says that $`c` does not start with a transpose and that $`\mathrm{NoPair}(c)`. An expression with $`\mathrm{NoPair}(e)` is in *normal form* for the pair rule.

For example, $`x+⟨B⟩` and $`T(x)+T(⟨B⟩)` are in normal form, because their transposes sit on a variable and a literal. $`T(T(x))` is not, and neither is $`⟨B⟩+T(T(x))`, which fails in its right operand.

In Lean, `notTrans` says "does not start with a transpose", and `NoPair` is a recursive function whose values are propositions. Each clause returns a `Prop` built from `True`, `False` and `∧`, so the definition reads like a list of rules. `notTrans` returns `False` at a transpose: that is where a pair would be.

```lean (name := NoPair)
def notTrans : Expr → Prop
  | .trans _ => False
  | _ => True

def NoPair : Expr → Prop
  | .lit _ | .var _ => True
  | .add l r => NoPair l ∧ NoPair r
  | .trans e => notTrans e ∧ NoPair e
```

:::annotatedFormula
$`(\forall c,\; f(c) \approx T(c)) \;\Longrightarrow\; \mathrm{walk}\ f\ e \approx e \qquad\land\qquad \mathrm{NoPair}(c) \;\Longrightarrow\; \mathrm{NoPair}(\mathrm{cancelPair}\ c)`

*Semantic local law (`cancelPair_equiv`)*: `walk_equiv` needs only `cancelPair c ≈ .trans c` on an arbitrary child `c` to lift equivalence across the whole expression tree `e`.

*Structural invariant (`cancelPair_normal`)*: when `c = opt e'` already satisfies `NoPair c`, stripping the top `.trans` in `c = .trans d` cannot expose a hidden `.trans` underneath `d`, because `notTrans d` and `NoPair d` were already part of `NoPair (.trans d)`!
:::

*Proof strategy.* Prove `opt_normal` by *structural induction* on `e`, factored through the helper lemma `cancelPair_normal : NoPair c → NoPair (cancelPair c)`. Why does `cancelPair` never need to recurse deeper when `c = .trans d`? Because bottom-up traversal ensures the induction hypothesis `ih : NoPair (opt e')` already holds for the child `c = opt e'`. Unpacking `NoPair (.trans d)` gives `notTrans d ∧ NoPair d`; `NoPair d` is the exact goal after `cancelPair (.trans d)` returns `d`!

*Theorem 5.5 (The output is in normal form).* $`\mathrm{NoPair}(\mathrm{opt}(e))` for every expression $`e`.

_Proof._ First, if $`\mathrm{NoPair}(c)` then $`\mathrm{NoPair}(\mathrm{cancelPair}(c))`. If $`c=T(d)`, then $`\mathrm{cancelPair}(c)=d`, and $`\mathrm{NoPair}(d)` is the second half of $`\mathrm{NoPair}(T(d))`. Otherwise $`\mathrm{cancelPair}(c)=T(c)`; here $`c` does not start with a transpose and $`\mathrm{NoPair}(c)` holds, so $`\mathrm{NoPair}(T(c))`.

Now use structural induction on $`e`. The leaves are in normal form. For $`T(c)`, $`\mathrm{opt}(T(c))=\mathrm{cancelPair}(\mathrm{opt}(c))`; the induction hypothesis gives $`\mathrm{NoPair}(\mathrm{opt}(c))`, and the first step keeps it. For $`l+r`, the two induction hypotheses form the conjunction. □

The first case does the real work. If the processed child $`c'=\mathrm{opt}(c)` is $`T(d)`, then $`T(c')` would be a pair, and $`\mathrm{cancelPair}` erases it. The induction hypothesis says that $`c'` has no pair, so neither has $`d`. This proof uses only the two clauses of $`\mathrm{cancelPair}`, not the meaning of expressions. Preservation of the result is a separate fact, Theorem 5.3.

On a concrete expression, $`\mathrm{opt}(⟨B⟩+T(T(T(x))))=⟨B⟩+T(x)`. $`\mathrm{NoPair}(⟨B⟩+T(x))` is the conjunction of $`\mathrm{NoPair}(⟨B⟩)`, true for a literal, and $`\mathrm{NoPair}(T(x))`, true because $`x` is a variable. The input is not in normal form: "$`T(T(x))` does not start with a transpose" is false.

In Lean, `cancel_normal` is the first step and `opt_normal` the induction. `h.2` is the second half of `NoPair (.trans d)`. `⟨True.intro, h⟩` builds the conjunction of `notTrans c`, which computes to `True` and is proved by `True.intro`, and `NoPair c`. In `opt_normal`, `trivial` proves the leaf goals, which compute to `True`.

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

Notice also why the structural invariant `NoPair` had to inspect every subtree rather than only the root. Suppose a weaker predicate `NoRootPair` checked only that the top of an expression is not $`T(T(\_))`. On $`⟨B⟩+T(T(x))`, `NoRootPair` holds even though a pair hides inside the right operand. Worse, *structural induction* on `NoRootPair (opt e)` gets stuck in the `trans c` case: when $`\mathrm{opt}(c)=T(d)`, `cancelPair` strips the outer layer and returns $`d`, yet a root-only *induction hypothesis* on $`T(d)` records nothing about whether $`d` itself starts with a double *transpose*. Strengthening the invariant to `NoPair` packs both `notTrans d` and `NoPair d` inside `NoPair (.trans d)`, which is why `exact h.2` closed the `trans d` branch of `cancel_normal` in one step.

```lean -keep
def NoRootPair : Expr → Prop
  | .trans (.trans _) => False
  | _ => True

example : NoRootPair (.add (.lit B) (.trans (.trans (.var "x")))) := trivial

example : ¬ NoPair (.add (.lit B) (.trans (.trans (.var "x")))) :=
  fun h => h.2.1
```

One more fact follows the same induction: if $`\mathrm{NoPair}(e)` then $`\mathrm{opt}(e)=e`. With Theorem 5.5 it gives $`\mathrm{opt}(\mathrm{opt}(e))=\mathrm{opt}(e)`, so a second run of the optimizer changes nothing. This property is *idempotence*. You prove both in the exercise [C05-IDEMPOTENT](chapter-05/index.html#C05-IDEMPOTENT).

# Both properties are needed
%%%
tag := "two-properties"
%%%

Each theorem alone admits a wrong optimizer. Three transformations show this. $`\mathrm{unchanged}(e)=e` returns its input. $`\mathrm{walk}\ T` puts a $`T` back at every transpose, so it rebuilds its input. $`\mathrm{walk}\ \mathrm{badDrop}` uses the local function $`\mathrm{badDrop}(c)=c`, which drops every transpose the traversal visits.

:::table +header
*
  * Transformation
  * Theorem 5.3 (preservation)
  * Theorem 5.5 (normal form)
*
  * $`\mathrm{unchanged}`, $`\mathrm{walk}\ T`
  * holds
  * fails: $`T(T(x))` stays.
*
  * $`\mathrm{walk}\ \mathrm{badDrop}`
  * fails: $`T(x)` becomes $`x`.
  * holds: no transpose is left.
*
  * $`\mathrm{opt}`
  * holds
  * holds
:::

The first row keeps the meaning but not the structure. For $`e=T(T(x))` the output is $`e`, and the first half of $`\mathrm{NoPair}(e)`, $`\mathrm{notTrans}(T(x))`, is false. The second row has the structure but loses the meaning. Its output has no transpose at all, so it is in normal form. It violates the _assumption_ of Theorem 5.3: in $`ρ_A`, $`\mathrm{badDrop}(x)` has the 2×3 value $`A`, while $`T(x)` has the 3×2 value $`τ(A)`. With the law broken, the conclusion breaks too, and $`\mathrm{walk}\ \mathrm{badDrop}\ (T(x))=x` is not equivalent to $`T(x)`. The two defects fail different theorems, which is why the chapter proves two.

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

The constructor `Expr.trans` is itself a function `Expr → Expr`, so `walk Expr.trans` passes it as the local function. `unchanged_not_normal` is `fun h => h.1`: the first half of `h : NoPair (T (T x))` is `notTrans (T x)`, which is `False`. `badDrop_normal` has the shape of Theorem 5.5, but in the transpose case `badDrop` returns its argument, so the induction hypothesis is already the goal. `not_equiv_of_observe` is the tool of §4.1.

A defect can hide behind a badly chosen input. For the symmetric matrix $`[[0,1],[1,2]]`, $`\mathrm{badDrop}(x)` and $`T(x)` have the same value. For $`[[0,1],[2,3]]` the entries differ, since $`T(x)=[[0,2],[1,3]]`, and for $`A` even the shapes differ. The exercise [C05-SYMMETRY](chapter-05/index.html#C05-SYMMETRY) asks for such inputs.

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

The optimizer is now a function with two proved properties. Chapter 6 turns to the target of the compiler. To add $`x` and $`B` at the root of $`x+⟨B⟩`, a machine that reads one instruction at a time must keep the value of $`x` while it reads $`B`; Chapter 6 keeps it on a stack.

# Going further
%%%
tag := "ch05-going-further"
%%%

The main line ends with Theorem 5.5. This section says what the two theorems do not claim about cost, asks whether different orders of rewriting meet again, and proves that rewriting stops.

## What the theorems do not say about cost
%%%
tag := "optimizer-cost"
%%%

$`≈` compares final results only. It says nothing about how many additions a computation performs or which matrices it builds on the way, so this chapter does not prove that $`\mathrm{opt}(e)` runs faster. That claim would need a cost model. Normal form is not minimality either. $`T(x)+T(y)` has two transposes and no pair, so $`\mathrm{opt}` returns it unchanged. Rewriting it to $`T(x+y)` would save a transpose, but §4.6.1 showed that the two expressions are not equivalent.

```lean
example : opt distLeft = distLeft := rfl
```

## Different orders, one result
%%%
tag := "confluence"
%%%

$`T(T(x))+T(T(y))` has two first steps, and they give different expressions (§4.2, §4.5). Both paths reach $`x+y` after two steps. A rewriting system in which any two paths from one expression can always be continued to a common expression is called *confluent*. For the pair rule this holds, and $`\mathrm{opt}` picks one path. For a general system confluence needs a proof, and the methods for it are beyond this book.

## Rewriting stops
%%%
tag := "termination"
%%%

Every rewrite step removes two transposes, so no expression admits an infinite sequence of steps. To state this, count the nodes of an expression.

```lean (name := size)
def size : Expr → Nat
  | .lit _ | .var _ => 1
  | .trans e => size e + 1
  | .add l r => size l + size r + 1

example : size bigE = 5 := rfl
example : size (opt bigE) = 3 := rfl
```

If $`u⟶v` by one step, then $`\mathrm{size}(v)<\mathrm{size}(u)`. Pair takes $`T(T(d))` of size $`\mathrm{size}(d)+2` to $`d`. The other three rules add the same number of nodes on both sides, so the inequality of the premise carries over. A sequence of steps from $`e` therefore has at most $`\mathrm{size}(e)` steps, because the size is a natural number that drops at each step. Pair in fact removes two nodes, but the bound needs only the drop. The strict inequality is also what the other three rules carry over. Such a measure proves *termination*. The homework [C05-TERMINATE](chapter-05/index.html#C05-TERMINATE) carries out the proof in Lean with `omega`.

# Summary
%%%
tag := "ch05-summary"
number := false
%%%

The numbered definitions and theorems of this chapter:

:::table +header
*
  * Number
  * Statement
  * Lean name
*
  * Definition 5.1
  * A traversal applies a local function at every transpose, after processing the child; the optimizer uses $`\mathrm{cancelPair}`.
  * `walk`, `cancelPair`, `opt`
*
  * Lemma 5.2
  * (a) $`\mathrm{cancelPair}(c)≈T(c)`. (b) In one environment, the local law gives the result of $`\mathrm{walk}\ f\ e` for every $`e`.
  * `cancelPair_equiv`, `walk_value`
*
  * Theorem 5.3
  * If $`f(c)≈T(c)` for every $`c`, then $`\mathrm{walk}\ f\ e≈e`; in particular $`\mathrm{opt}(e)≈e`.
  * `walk_equiv`, `opt_equiv`
*
  * Definition 5.4
  * No transpose sits directly on a transpose anywhere in the expression.
  * `notTrans`, `NoPair`
*
  * Theorem 5.5
  * The output of $`\mathrm{opt}` is in normal form.
  * `cancel_normal`, `opt_normal`
:::

The Lean constructs of this chapter, in the order of the sections. The last column says whether a construct is new here or applies one from an earlier chapter in a new way.

:::table +header
*
  * Construct
  * What it does
  * Status
*
  * `(f : Expr → Expr)` as an argument
  * Gives a definition a function as a parameter; `walk` works for every local function.
  * New
*
  * `fail_if_success tac`
  * Succeeds only if `tac` fails; records a tactic that does not apply.
  * New
*
  * `def … : Expr → Prop` by recursion
  * Defines a proposition clause by clause from `True`, `False` and `∧` (`NoPair`, `notTrans`).
  * New in the main text; the homework C02-NOERR used one
*
  * `True.intro`, `trivial`
  * Prove a goal that is `True`, or that computes to `True`.
  * New
*
  * `⟨_, _⟩`, `h.1`, `h.2` on a recursive `Prop`
  * Build and take apart a conjunction that a definition computes to.
  * Chapter 0, applied in §5.3
*
  * `Expr.trans` as a function
  * A constructor passed where a function is expected (`walk Expr.trans`).
  * New
*
  * `omega` after `simp only [size]`
  * Unfolds a measure and closes the linear inequality that remains.
  * Chapter 0, applied in C05-TERMINATE (§5.5.3)
:::

The last command lists the axioms that the two central theorems rely on. `propext` is a standard axiom of the Lean core, and a `sorry` left in a proof would add `sorryAx`.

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

The practice problems of this chapter are in the [Exercises](chapter-05/index.html#ch05-exercises) and [Homework](chapter-05/index.html#ch05-homework) sections.

::::proofExercise "Board exercise — Why top-only or top-down passes miss newly exposed pairs"
Compare §5.4's `topOnce` and a top-down pass against bottom-up `walk` on `T(T(T(T(x))))` and `T(⟨B⟩ + T(T(x)))`, and explain why `walk` remains modular when combined with `C05-LITERAL`'s `foldLiteral`.

1. On `T(T(T(T(x))))` and `T(⟨B⟩ + T(T(x)))`, `topOnce` strips at most one outer pair, leaving `T(T(x))` and `T(⟨B⟩ + T(T(x)))`, both of which violate `NoPair`.
2. Furthermore, when `walk` is instantiated with a local rule like `foldLiteral` (or any rule whose child transformation changes which constructor sits at the child's root), a top-down check inspects the parent *before* its child reaches normal form, whereas bottom-up `walk` always passes `cancelPair` an already-normalized child `c` satisfying `NoPair c`.
::::

# Further reading
%%%
tag := "ch05-further"
number := false
%%%

* Tobias Nipkow and Gerwin Klein, [_Concrete Semantics with Isabelle/HOL_](https://concrete-semantics.org/), Springer, 2014, §3.1.3 “Constant Folding”. An optimizer for arithmetic expressions defined by recursion, with its preservation proved by structural induction.
* Anne Baanen, Alexander Bentkamp, Jasmin Blanchette, Xavier Généreux, Johannes Hölzl and Jannis Limperg, [_The Hitchhiker's Guide to Logical Verification_](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf), 2026 desktop edition, §2.2 “Function Definitions”, §5.2 “Structural Induction” and §5.3 “Structural Recursion”. Higher-order functions, the goals that structural induction produces, and why structural recursion terminates.
* Franz Baader and Tobias Nipkow, _Term Rewriting and All That_, Cambridge University Press, 1998, Chapter 2 “Abstract Reduction Systems”. Confluence and termination of rewriting in general.

# Exercises
%%%
tag := "ch05-exercises"
number := false
%%%

These are hand calculations, counterexamples and short Lean proofs that use the definitions of the main text directly. Write on paper first, before you solve them in Lean. Copying a starter file and running the checker work as described at the head of the [Chapter 1 exercises](chapter-01/index.html#ch01-exercises).

## C05-APPLY · Applying the rules by hand ★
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

Hint: $`\mathrm{opt}` processes the children first. Starting from the innermost $`T(x)`, apply $`\mathrm{cancelPair}` once per layer and write the steps in a table, as in §5.1.

[Solution ↓](chapter-05/index.html#sol-C05-APPLY)

## C05-SYMMETRY · Symmetric and asymmetric ★
%%%
tag := "C05-SYMMETRY"
%%%

1. Choose a square matrix `blindM` for which `badDrop` applied to $`x` looks the same as $`T(x)`, and a square matrix `sharpM` for which they differ in the entries (`ex4a_blind`, `ex4a_sharp`).
1. Reproduce the third statement of §4.6.1 on other inputs. Choose `xs` and `ys` so that, with `xs` put in $`x` and `ys` put in $`y`, $`T(x)+T(y)` and $`T(x+y)` fail with different pairs of shapes (`ex4b`). The two shapes must not both be square. Find the reason in §4.6.1 and write it down.

```
cp -n exercises/05/C05-SYMMETRY.lean MyC05Symmetry.lean
python3 check_exercise.py C05-SYMMETRY MyC05Symmetry.lean
```

Hint: a square matrix $`m` has $`τ(m)=m` exactly when $`m[i,j]=m[j,i]` at every coordinate, so put different numbers at $`(0,1)` and $`(1,0)` in `sharpM`. For `ex4b`, look at the row of the table in §4.6.1 where the two expressions give different errors.

[Solution ↓](chapter-05/index.html#sol-C05-SYMMETRY)

## C05-IDEMPOTENT · Fixed points and idempotence ★★
%%%
tag := "C05-IDEMPOTENT"
%%%

Prove the fact stated at the end of §5.3, and combine it with Theorem 5.5 to obtain idempotence.

1. If $`\mathrm{NoPair}(e)` then $`\mathrm{opt}(e)=e` (`opt_fixed`).
1. From this fact and Theorem 5.5, obtain $`\mathrm{opt}(\mathrm{opt}(e))=\mathrm{opt}(e)` (`opt_idem`).

```
cp -n exercises/05/C05-IDEMPOTENT.lean MyC05Idempotent.lean
python3 check_exercise.py C05-IDEMPOTENT MyC05Idempotent.lean
```

Hint: in the transpose case, unfold `opt` with `simp only [opt, walk] at *` and use the induction hypothesis; the goal becomes `cancelPair c = .trans c`. Since `h.1` says that $`c` does not start with a transpose, split with `cases c`.

[Solution ↓](chapter-05/index.html#sol-C05-IDEMPOTENT)

## C05-REACH · `opt e` is reachable by the rules ★★
%%%
tag := "C05-REACH"
%%%

`Steps` is zero or more uses of `Rewrites`. The starter file gives three lemmas, `steps_append`, `steps_congrT` and `steps_congrAdd`. Use them to prove that $`\mathrm{opt}(e)` is obtained from $`e` by finitely many rule uses (`opt_steps`).

```
cp -n exercises/05/C05-REACH.lean MyC05Reach.lean
python3 check_exercise.py C05-REACH MyC05Reach.lean
```

Hint: in the transpose case, first move the induction hypothesis inside the transpose to get $`T(c)⟶^{*}T(\mathrm{opt}(c))`. Then split with `cases hc : opt c` into the case where $`\mathrm{cancelPair}` erases a pair and the cases where it puts the $`T` back.

[Solution ↓](chapter-05/index.html#sol-C05-REACH)

# Homework
%%%
tag := "ch05-homework"
number := false
%%%

These problems extend the language and the rules. Copying a starter file and checking it work as in the exercises.

The homework problem [C05-SCALE](chapter-05/index.html#C05-SCALE) and the homework of Chapter 7 share a traversal over `SExpr`, the extended language of Chapter 2. `SExpr` adds the scalar multiple $`a·e` with an integer factor $`a`, and the three definitions below are $`\mathrm{walk}`, $`\mathrm{cancelPair}` and $`\mathrm{opt}` with one more case for the scalar multiple. That case processes only the child and keeps the factor.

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

## C05-LITERAL · Folding literals ★★
%%%
tag := "C05-LITERAL"
%%%

Add the rule $`T(⟨m⟩)⟶⟨τ(m)⟩`. The new judgment `Rewrites₂` is the four rules of `Rewrites` plus `lit`.

1. Prove the new case of Theorem 4.5 (the `lit` case of `Rewrites₂.sound`).
1. Reuse `walk_equiv` (Theorem 5.3) to obtain preservation for `walk foldLiteral`, the traversal that also folds literals. In the case split of `foldLiteral_equiv`, find the child for which the assumption `∀ c, f c ≈ T(c)` first needs a new proof.
1. $`\mathrm{opt}` does nothing to $`T(⟨B⟩)`, but `walk foldLiteral` computes it. Write the result in `foldedB` (`foldedB_spec`).

```
cp -n exercises/05/C05-LITERAL.lean MyC05Literal.lean
python3 check_exercise.py C05-LITERAL MyC05Literal.lean
```

Hint: unfold `eval ρ (.trans (.lit m))` and `eval ρ (.lit (transpose m))` separately. Both are the same `Except.ok` value.

[Solution ↓](chapter-05/index.html#sol-C05-LITERAL)

## C05-SCALE · Scalar multiples ★★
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

Hint: for part 3 one environment is enough. Apply the assumption `h` to `ρD`. The equation saying that the left expression gives an error is proved by `rfl`; rewriting with it leaves an assumption that equates an error with an `ok` value.

[Solution ↓](chapter-05/index.html#sol-C05-SCALE)

## C05-TERMINATE · Every step makes the expression smaller ★★★
%%%
tag := "C05-TERMINATE"
%%%

§5.5.3 argued on paper that rewriting stops. Prove it in Lean, with the function `size` of §5.5.3.

1. One rewrite step makes the expression smaller: `Rewrites u v` implies `size v < size u` (`rewrites_size_lt`). Use rule induction on the step.
1. Zero or more steps never make it larger: `Steps u v` implies `size v ≤ size u` (`steps_size_le`).
1. On paper: why does part 1 rule out an infinite sequence of steps from one expression?

```
cp -n exercises/05/C05-TERMINATE.lean MyC05Terminate.lean
python3 check_exercise.py C05-TERMINATE MyC05Terminate.lean
```

Hint: `omega` does not unfold `size`. In each case, first write `simp only [size]` so that the goal becomes an inequality between sums, then let `omega` combine it with the induction hypothesis.

[Solution ↓](chapter-05/index.html#sol-C05-TERMINATE)

# Solutions
%%%
tag := "ch05-solutions"
number := false
%%%

## C05-APPLY · Applying the rules by hand
%%%
tag := "sol-C05-APPLY"
%%%

$`\mathrm{opt}` processes the layers from the inside out: $`\mathrm{cancelPair}(x)=T(x)`, above it $`\mathrm{cancelPair}(T(x))=x`, then $`T(x)` again, and finally $`x`. Four layers are two pairs, so both disappear and $`x` remains. As a sequence of rule uses, apply Pair twice at the root. The first step, with $`d=T(T(x))`, reduces four layers to two, and the second step uses $`d=x`.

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

## C05-IDEMPOTENT · Fixed points and idempotence
%%%
tag := "sol-C05-IDEMPOTENT"
%%%

On a `NoPair` expression, $`\mathrm{cancelPair}` only puts transposes back. The transpose branch shows that the child is not a transpose (`h.1`) and so leaves the $`T` in place, and the addition branch uses the two induction hypotheses. Hence $`\mathrm{opt}(e)` is `NoPair` by Theorem 5.5, and applying $`\mathrm{opt}` once more does not change it.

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

## C05-TERMINATE · Every step makes the expression smaller
%%%
tag := "sol-C05-TERMINATE"
%%%

Rule induction gives four cases. For Pair the goal is $`\mathrm{size}(d)<\mathrm{size}(d)+1+1` after unfolding. For InT it is $`\mathrm{size}(v)+1<\mathrm{size}(u)+1`, and for InL and InR the other operand adds the same number on both sides; in these three cases the induction hypothesis $`\mathrm{size}(v)<\mathrm{size}(u)` is what `omega` needs. For `Steps`, the case `refl` is $`\mathrm{size}(e)≤\mathrm{size}(e)`, and the case `step` combines part 1 for the first step with the induction hypothesis for the rest.

A sequence $`e_0⟶e_1⟶e_2⟶⋯` gives $`\mathrm{size}(e_0)>\mathrm{size}(e_1)>\mathrm{size}(e_2)>⋯`. A strictly decreasing sequence of natural numbers that starts at $`\mathrm{size}(e_0)` has at most $`\mathrm{size}(e_0)` steps, so every sequence of steps is finite.

```lean -keep
theorem rewrites_size_lt {u v : Expr} (h : Rewrites u v) : size v < size u := by
  induction h with
  | pair d => simp only [size]; omega
  | inT _ ih => simp only [size]; omega
  | inL r _ ih => simp only [size]; omega
  | inR l _ ih => simp only [size]; omega

theorem steps_size_le {u v : Expr} (h : Steps u v) : size v ≤ size u := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step r _ ih => have := rewrites_size_lt r; omega
```

```lean -show
end Chapter05
```
