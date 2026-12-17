import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Ch03

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Semantic Equivalence and Rewrite Rules" =>
%%%
tag := "ch04"
file := "chapter-04"
%%%

:::chapterGuide
*In this chapter.* Define semantic equivalence over values and first errors, prove soundness of pair-erasure rewrite rules, and read rewriting through contexts and inversion.

*Prerequisites.* Chapter 2 `eval`, the evaluation rules and rule induction of Chapter 3, and structural induction on expressions.

*Next.* Chapter 5 defines the one-pass optimizer `opt` and proves that it preserves meaning and removes every adjacent pair.
:::

*Lean 4* · [ToyJaxBook.Core.Ch04](lean/Ch04.html) (rewriting and equivalence) · [All Lean sources](lean/index.html)

Look again at the expression $`E=T(T(x+⟨B⟩))` that Chapter 2 evaluated. If $`x` holds the matrix $`A`, then $`E` transposes the sum $`S=A+B` twice and returns $`S`. If $`x` holds $`D`, the inner addition fails because the shapes do not match, and that error passes through both transposes unchanged. The expression $`x+⟨B⟩`, which drops the two outer $`T`s, behaves exactly the same on both inputs. May a compiler, then, replace $`E` by $`x+⟨B⟩` before it sees any input? In general, may it erase $`T(T(e))` to $`e`? Equal values are not enough. On an input where the addition fails, the same error must come out as well, and the claim must still hold when the erased spot sits inside a larger addition.


```lean -show
namespace Chapter04

open Chapter01 (Matrix shape transpose transpose_twice sample column view toRows)
open Chapter01 (scaleMatrix)
open Chapter02 (Expr Env eval inputs observe Observation EvalError SExpr seval)
```

# What we take from the earlier chapters
%%%
tag := "equivalence-prerequisites"
number := false
%%%

To follow the question by calculation we need a few results of Chapters 1 to 3. A matrix value $`m` consists of a number of rows $`r`, a number of columns $`c`, and an integer $`m[i,j]` for every coordinate with $`0≤i<r` and $`0≤j<c`. We write its shape as $`r×c`. The transpose $`τ(m)` swaps rows and columns: its shape is $`c×r` and $`τ(m)[i,j]=m[j,i]`. The matrix law of Chapter 1 is $`τ(τ(m))=m`. Swapping twice puts both axes back in place, and the coordinate $`(i,j)` goes to $`(j,i)` and back to $`(i,j)`. This chapter cites the law as the Lean theorem `transpose_twice`. The matrices in our examples are $`A` and $`D` from Chapter 1, $`B` added in Chapter 2, and $`S`, which is $`A+B`.

:::table +header
*
  * Name
  * Shape
  * Rows
*
  * $`A`
  * 2×3
  * \[−2, −1, 0\], \[1, 2, 3\]　(entries $`3i+j−2`)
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
*
  * $`τ(S)`
  * 3×2
  * \[−1, 2\], \[0, 3\], \[1, 4\]
:::

There are four kinds of expression: a literal $`⟨m⟩`, a variable $`x`, a transpose $`T(e)`, and an addition $`l+r`. An environment $`ρ` gives a matrix to every name. This chapter uses only two environments. $`ρ_A` gives $`A` to $`x`, $`ρ_D` gives $`D` to $`x`, and both give $`D` to the other name $`y`. The expression that this book uses to the end is $`E`. In Lean it is the fragment below.

```lean (name := matrices)
def A : Matrix := sample
def D : Matrix := column
def B : Matrix := ⟨2, 3, fun _ _ => 1⟩
```

```lean (name := envs)
def ρA : Env := inputs A D
def ρD : Env := inputs D D
```

```lean (name := sumExpr)
def sumExpr : Expr := .add (.var "x") (.lit B)
def bigE : Expr := .trans (.trans sumExpr)
```

```lean -show
example : Chapter04.A = Chapter02.A := rfl
example : Chapter04.B = Chapter02.B := rfl
example : Chapter04.D = Chapter02.D := rfl
example : Chapter04.ρA = Chapter02.ρA := rfl
example : Chapter04.ρD = Chapter02.ρD := rfl
example : Chapter04.sumExpr = Chapter02.sumExpr := rfl
example : Chapter04.bigE = Chapter02.bigE := rfl

#guard view A == ((2, 3), [[-2, -1, 0], [1, 2, 3]])
#guard view D == ((3, 1), [[2], [1], [0]])
#guard view B == ((2, 3), [[1, 1, 1], [1, 1, 1]])
#guard observe ρA sumExpr == .ok ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard observe ρA (.trans sumExpr) == .ok ((3, 2), [[-1, 2], [0, 3], [1, 4]])
#guard observe ρA bigE == .ok ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard observe ρD sumExpr == .error (.shapeMismatch (3, 1) (2, 3))
#guard observe ρD bigE == .error (.shapeMismatch (3, 1) (2, 3))
```

An evaluation result is $`\mathrm{ok}(m)` or $`\mathrm{error}(\mathrm{mismatch}(p,q))`. Here $`p` and $`q` are the shapes of the two operands that could not be added, the left shape first. Chapter 3 wrote evaluation as eight rules (Definition 3.1) and proved that the results these rules justify are exactly the results of the function `eval ρ e` (Theorem 3.2). The eight rules are one for literals, one for variables, two for transposes (the child succeeds, or fails), and four for additions (the left fails; the left succeeds and the right fails; both axes agree and the addition succeeds; an axis differs and it fails). This chapter uses four equations of the function. Each proof is `rfl`, because unfolding the definitions turns both sides into the same term.

```lean (name := eval_eqs)
theorem eval_lit (ρ : Env) (m : Matrix) : eval ρ (.lit m) = .ok m := rfl

theorem eval_var (ρ : Env) (x : String) : eval ρ (.var x) = .ok (ρ x) := rfl

theorem eval_trans (ρ : Env) (e : Expr) :
    eval ρ (.trans e) = (eval ρ e).map transpose := rfl

theorem eval_add (ρ : Env) (l r : Expr) :
    eval ρ (.add l r) =
      (eval ρ l).bind fun a => (eval ρ r).bind fun b => Chapter02.addMatrices a b := rfl
```

The last equation is the fact used throughout this chapter. An addition evaluates its left operand first. If the left fails, the addition ends with that error and never looks at the right. Only when the left succeeds does it evaluate the right, and when two values $`a` and $`b` come out, `addMatrices` compares the lengths of both axes. It succeeds with $`a[i,j]+b[i,j]` at every coordinate only when the numbers of rows and of columns both agree, and it fails with $`\mathrm{mismatch}(\mathrm{shape}\ a,\ \mathrm{shape}\ b)` as soon as one of them differs. A transpose applies $`τ` only when its child succeeds (`Except.map`); when the child fails it returns that error unchanged.

Now evaluate $`E` to the end in both environments. The entries of $`S` are $`A[i,j]+B[i,j]`, so the first row is $`−2+1=−1`, $`−1+1=0`, $`0+1=1` and the second row is $`1+1=2`, $`2+1=3`, $`3+1=4`. In $`ρ_D` the left operand $`D` is 3×1 and the right operand $`B` is 2×3, so the numbers of rows differ: $`3≠2`. An addition succeeds only when both axes agree, so it fails with $`\mathrm{mismatch}(3×1,\,2×3)`, and the two transposes pass this error on unchanged.

:::table +header
*
  * Subexpression
  * Result in $`ρ_A`
  * Result in $`ρ_D`
*
  * $`x`
  * $`\mathrm{ok}(A)`
  * $`\mathrm{ok}(D)`
*
  * $`⟨B⟩`
  * $`\mathrm{ok}(B)`
  * $`\mathrm{ok}(B)`
*
  * $`x+⟨B⟩`
  * $`\mathrm{ok}(S)`
  * $`\mathrm{error}(\mathrm{mismatch}(3×1,\,2×3))`
*
  * $`T(x+⟨B⟩)`
  * $`\mathrm{ok}(τ(S))`, 3×2
  * the same error
*
  * $`E=T(T(x+⟨B⟩))`
  * $`\mathrm{ok}(τ(τ(S)))=\mathrm{ok}(S)`
  * the same error
:::

Read the $`ρ_A` column of the table first. In $`ρ_A`, $`E` transposes the sum $`S` twice and comes back to $`S`. Put a finger on the two outer $`T`s and draw next to it the tree $`x+⟨B⟩` without those two nodes: in this environment the two trees have the same value. But a check in one environment is not a proof for all environments. May we apply this transformation before the input is fixed? That is the question of this chapter.

The $`ρ_D` column is a different kind of test. In $`ρ_D` no value comes out; the error $`\mathrm{mismatch}(3×1,\,2×3)` made by the inner addition passes through the two transposes. The expression $`x+⟨B⟩` gives the same error. Had we compared only inputs that produce values, this environment would never have entered the test. So the definition of "the same" must cover the case where both expressions give an error, and it must say how much of the error has to agree. §4.1 settles this.

Placing the rewritten expression inside a larger addition raises one more question. In $`⟨B⟩+T(T(x))` the left operand $`⟨B⟩` succeeds, so it seems safe to erase the two transposes on the right. But in $`(⟨B⟩+⟨D⟩)+T(T(x))` the left fails first and the right is never used in the result. To reuse an equation obtained for a small expression in places like this we need a justification. The four rules of §4.2 and the proof of §4.3 provide it.


# What "the same result" means
%%%
tag := "same-result"
%%%

The introduction gave us two demands. If a value comes out it must be the same value, and if an error comes out it must be the same error. Read $`u≈v` as "whatever input we supply, the two expressions return the same matrix or stop with the same first error". The definition writes this sentence as a formula. Defining sameness of meaning by comparing the results on every input follows the definition introduced in the further reading of Chapter 1 of the companion textbook _Programming Languages_ (PL).

*Definition 4.1 (Semantic equivalence).* For two expressions $`u` and $`v`, $`u≈v` means that $`\mathrm{eval}\ ρ\ u=\mathrm{eval}\ ρ\ v` in every environment $`ρ`. If the result is a matrix, both axes and all entries agree; if it is an error, the cause of the error and the order of the two shapes agree as well.

Compare two expressions by hand. The expressions $`x+⟨B⟩` and $`⟨B⟩+x` differ only in the order of the operands, so they look the same. In $`ρ_A` the first gives $`A[i,j]+1` at every coordinate $`(i,j)` and the second gives $`1+A[i,j]`; integer addition is commutative, so both are $`S`. In $`ρ_D` the first fails with $`\mathrm{mismatch}(3×1,\,2×3)` and the second with $`\mathrm{mismatch}(2×3,\,3×1)`. Both fail because the shapes do not match, but Definition 4.1 demands that even the order of the two shapes agree, so the two errors differ. Hence $`x+⟨B⟩≈⟨B⟩+x` is false. The single environment $`ρ_D` proves that it is false.

This definition may feel too strict. One could define a weaker relation that compares values only on inputs where both succeed. Defined as "the values agree in every environment where both expressions succeed", it would make the two expressions above equal. But under this weaker relation an expression that fails in every environment, such as $`⟨B⟩+⟨D⟩`, is equal to every expression: no environment succeeds, so there is no value to compare. The relation would even allow an optimization that turns a program that should fail into one that computes successfully. The question this book asked at the start demands the same value on success and the same first error on failure. It is natural to choose a relation exactly as strong as that demand. The four statements of §4.5 show what this strictness leads to.

We should state one simplification. The environments of this book give a matrix to every name, so there is no "undefined variable" failure, and evaluation errors arise only from the shape check of an addition. A real language also has an error for a name it cannot find. Adding one more kind of error would not change the arguments of this chapter, though, because Definition 4.1 asks only that the whole error value agree, whatever the error is.

In Lean, Definition 4.1 is one line, and we connect it to `HasEquiv` from the core library. The symbol `≈` is notation that the Lean core already provides through the `HasEquiv` class. Defining a new infix operator of our own would clash with the core notation and cause an ambiguity error, so we connect them with an `instance`. Both sides of the equation have type `Except EvalError Matrix`. A matrix is a structure, so two matrix values are equal when both axes and the entry functions are equal.

```lean (name := Equiv)
def Equiv (u v : Expr) : Prop := ∀ ρ, eval ρ u = eval ρ v

instance : HasEquiv Expr := ⟨Equiv⟩
```

To show that two expressions are the same we must handle every environment, but to show that they differ one environment is enough. The lemma below uses this. `observe ρ e` turns the result into a form a person can read (the shape and the list of rows, or the error), and if the `observe` of two expressions differs in one environment, the two expressions are not equivalent. Applying the equivalence assumption `heq` to that environment would make the two results equal, and then their `observe` would be equal as well. Next we prove that `x + ⟨B⟩` and `⟨B⟩ + x` are not equivalent, using this lemma and the environment $`ρ_D`. `decide` checks by computation that the two observations differ.

```lean (name := not_equiv_of_observe)
theorem not_equiv_of_observe {u v : Expr} {ρ : Env}
    (h : observe ρ u ≠ observe ρ v) : ¬ u ≈ v :=
  fun heq => h (by unfold observe; rw [heq ρ])
```

```lean (name := swapExpr)
def swapExpr : Expr := .add (.lit B) (.var "x")
```

```lean -show
#guard observe ρA swapExpr == .ok ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard observe ρD swapExpr == .error (.shapeMismatch (2, 3) (3, 1))
```

```lean (name := not_equiv_comm)
theorem not_equiv_comm : ¬ sumExpr ≈ swapExpr :=
  not_equiv_of_observe (ρ := ρD) (by decide)
```

Three basic properties follow at once from the definition: $`u≈u`; if $`u≈v` then $`v≈u`; and if $`u≈v` and $`v≈w` then $`u≈w`. Each is reflexivity, symmetry or transitivity of equality used once for every $`ρ`, so `equiv_refl`, `equiv_symm` and `equiv_trans` in the fold below are one line each.

:::disclosure
Lean proofs that $`≈` is reflexive, symmetric and transitive

```lean
theorem equiv_refl (e : Expr) : e ≈ e := fun _ => rfl

theorem equiv_symm {u v : Expr} (h : u ≈ v) : v ≈ u := fun ρ => (h ρ).symm

theorem equiv_trans {u v w : Expr} (h₁ : u ≈ v) (h₂ : v ≈ w) : u ≈ w :=
  fun ρ => (h₁ ρ).trans (h₂ ρ)
```
:::

# A rule that erases one pair of transposes
%%%
tag := "pair-rule"
%%%

Let us now write "erase two transposes" as rules. Writing rules and turning them into an inductive predicate follows Chapter 9 of _The Hitchhiker’s Guide to Logical Verification_ (2026 edition; from now on, the _Hitchhiker’s Guide_). That book introduces rule induction in Section 6.3 and uses it for semantics in Chapter 9. Read the judgment $`u⟶v` as "erasing one double transpose at one place in the expression $`u` gives $`v`". One axiom does the erasing, and three rules that apply the axiom inside an expression do the rest.

*Definition 4.2 (Pair-erasure rules).* The judgment $`u⟶v` is defined by the following four rules.

$$`\dfrac{}{\text{T(T(d)) ⟶ d}}\;\textsf{Pair}\qquad \dfrac{\text{u ⟶ v}}{\text{T(u) ⟶ T(v)}}\;\textsf{InT}\qquad \dfrac{\text{u ⟶ v}}{\text{u + r ⟶ v + r}}\;\textsf{InL}\qquad \dfrac{\text{u ⟶ v}}{\text{l + u ⟶ l + v}}\;\textsf{InR}`

Pair has no premise: for every expression $`d` we may replace $`T(T(d))` by $`d`. Read InT as "if $`u` can be rewritten once to $`v`, then $`T(u)` can be rewritten once to $`T(v)`". InL does the same on the left of an addition and keeps the right operand $`r` as it is. Read InR as follows: "if the right operand $`u` can be rewritten once to $`v`, then $`l+u` can be rewritten to $`l+v` while the left operand $`l` stays as it is." None of the three In rules applies to a literal or a variable. A rule erases one pair at a time; erasing several pairs means using the rules several times.

Let us build derivations by hand. First, $`E⟶x+⟨B⟩` is a one-line derivation that uses Pair once with $`d=x+⟨B⟩`.

$$`\dfrac{}{\text{T(T(x+⟨B⟩)) ⟶ x+⟨B⟩}}\;\textsf{Pair}`

Second, $`⟨B⟩+T(T(x))⟶⟨B⟩+x` puts Pair with $`d=x` at the top and InR below it. The left operand $`l=⟨B⟩` comes along without a premise.

$$`\dfrac{\dfrac{}{\text{T(T(x)) ⟶ x}}\;\textsf{Pair}}{\text{⟨B⟩+T(T(x)) ⟶ ⟨B⟩+x}}\;\textsf{InR}`

Third, $`T(T(T(x)))⟶T(x)` has two derivations. We can use Pair at the root with $`d=T(x)`, or use Pair under InT with $`d=x`. The rules do not say which pair to erase, so there are two _positions_ to erase. In this expression both positions give the same result $`T(x)`.

$$`\dfrac{}{\text{T(T(T(x))) ⟶ T(x)}}\;\textsf{Pair}\qquad \dfrac{\dfrac{}{\text{T(T(x)) ⟶ x}}\;\textsf{Pair}}{\text{T(T(T(x))) ⟶ T(x)}}\;\textsf{InT}`

For the fourth expression, $`T(T(x))+T(T(y))`, the result depends on the position. Erasing the left pair gives $`x+T(T(y))`, erasing the right pair gives $`T(T(x))+y`, and these results are different expressions. So "two derivations" and "two results" say different things. The number of derivations is the number of positions where we can erase, and the number of results is the number of different expressions those positions produce.

$$`\dfrac{\dfrac{}{\text{T(T(x)) ⟶ x}}\;\textsf{Pair}}{\text{T(T(x))+T(T(y)) ⟶ x+T(T(y))}}\;\textsf{InL}\qquad \dfrac{\dfrac{}{\text{T(T(y)) ⟶ y}}\;\textsf{Pair}}{\text{T(T(x))+T(T(y)) ⟶ T(T(x))+y}}\;\textsf{InR}`

The same judgment can be read with other eyes. In the end, the three In rules write down, one step at a time, the path down to the place where the pair sits. Let us write that path down separately. Define a context $`C` with one hole by $`C ::= □ \mid T(C) \mid C+e \mid e+C`, and let $`C[u]` be the expression obtained by putting the expression $`u` in the hole $`□`. Here $`□` means "the hole is right here", $`T(C)` means "go one layer down", and $`C+e` and $`e+C` mean "go into the left or the right of an addition". For example, if $`C=⟨B⟩+T(□)` then $`C[T(x)]=⟨B⟩+T(T(x))` and $`C[x]=⟨B⟩+T(x)`. From this point of view $`u⟶v` says the same as "there are a context $`C` and an expression $`d` with $`u=C[T(T(d))]` and $`v=C[d]`".

*Fact (context view).* $`u⟶v` holds if and only if $`u=C[T(T(d))]` and $`v=C[d]` for some context $`C` and expression $`d`.

_Proof._ We show the two directions separately. First, from rules to contexts. We use rule induction on the derivation of $`u⟶v` and split into cases by the rule used last, at the bottom of the derivation. _Pair:_ take $`C=□`; then $`u=T(T(d))` and $`v=d`. _InT:_ the induction hypothesis gives $`C'` and $`d` with $`u'=C'[T(T(d))]` and $`v'=C'[d]`. Taking $`C=T(C')` gives $`T(u')=C[T(T(d))]` and $`T(v')=C[d]`. _InL:_ the conclusion has the form $`u'+r`, so $`C=C'+r`. _InR:_ the conclusion has the form $`l+u'`, so $`C=l+C'`.

The converse direction, from contexts to rules, is induction on the structure of $`C`. If $`C=□`, then $`T(T(d))⟶d` is Pair itself. If $`C=T(C')`, apply InT to the induction hypothesis $`C'[T(T(d))]⟶C'[d]`. If $`C=C'+r`, use InL, and if $`C=l+C'`, use InR. For example, the second derivation above has $`C=⟨B⟩+□` and $`d=x`, and the two derivations of the third are $`C=□`, $`d=T(x)` and $`C=T(□)`, $`d=x`. □

Let us also see what happens when a rule is written wrongly. Suppose Pair were written as $`T(d)⟶d`. This rule erases every transpose; it is the same defect that §5.2 calls `badDrop`. In $`ρ_A` with $`d=x`, the left side $`T(x)` has the 3×2 value $`τ(A)` and the right side $`x` has the 2×3 value $`A`. The shapes already differ, so the two expressions are not equivalent. This means that the soundness theorem we prove later breaks in the Pair case. One wrongly written rule breaks the whole theorem, so it is worth reading the rules aloud before proving anything. Section 9.4 of the _Hitchhiker’s Guide_ gives a similar warning: one wrong variable name in a substitution rule creates a nondeterminism that can replace an arbitrary variable.

# Why the rules do not change the result
%%%
tag := "rule-soundness"
%%%

Now erase two transposes in the middle of an expression. If that part computes the same result, does the addition containing it compute the same result as well? The proof splits this question in two and answers the parts in turn. The first question is about the erased place itself: if we transpose an expression $`d` twice, is the result of $`d` unchanged? Lemma 4.3 answers it. The second question is about the expression around that place: if a subexpression has the same result, does the expression containing it have the same result? The congruence facts answer it. Theorem 4.4 follows the derivation tree of $`u⟶v`, using the first answer for Pair at the bottom and the second answer for each layer of InT, InL and InR stacked above it.

*Lemma 4.3 (One pair of transposes).* For every expression $`d`, $`T(T(d))≈d`.

_Proof._ Take an arbitrary environment $`ρ`. Using the evaluation equation for transposes twice, $`\mathrm{eval}\ ρ\ (T(T(d)))` is the result of $`\mathrm{eval}\ ρ\ d` with $`τ` applied twice. So it suffices to split into cases on what $`\mathrm{eval}\ ρ\ d` returns. However many additions $`d` contains, there are only two cases, because the proof looks only at the result of $`d`, not at the form of $`d`.

_Case: $`d` fails with an error $`δ`._ A transpose passes an error on unchanged, so the result of $`T(T(d))` is also $`\mathrm{error}(δ)`, and the result of $`d` is $`\mathrm{error}(δ)`. The two sides agree.

_Case: $`d` returns a matrix $`m`._ The result of $`T(T(d))` is $`\mathrm{ok}(τ(τ(m)))`. By the matrix law $`τ(τ(m))=m` of Chapter 1 this is $`\mathrm{ok}(m)`, the result of $`d`. □

Check both cases on two concrete inputs. If $`d=x+⟨B⟩` and $`ρ=ρ_A`, the result of $`d` is $`\mathrm{ok}(S)`, so we are in the second case. $`T(T(d))` gives $`τ(τ(S))=S`, and $`S` is the result of $`d`. If $`ρ=ρ_D`, the result of $`d` is $`\mathrm{error}(\mathrm{mismatch}(3×1,\,2×3))`, so we are in the first case, and the two transposes pass the error on twice. The earlier table already showed these two rows. What the lemma adds is that for every $`d` and every $`ρ` one of the two cases occurs.

On to the second question. The three facts below are used when we rewrite the child of a transpose, the left of an addition, and the right of an addition. This property, that equivalence survives replacing a subexpression, is what Section 11.8 of the _Hitchhiker’s Guide_ treats as the congruence rules of program equivalence.

*Congruence facts.* If $`u≈v`, then (ⓐ) $`T(u)≈T(v)`, (ⓑ) $`u+r≈v+r` for every $`r`, and (ⓒ) $`l+u≈l+v` for every $`l`.

_Proof._ Take an environment $`ρ` and obtain $`\mathrm{eval}\ ρ\ u=\mathrm{eval}\ ρ\ v` from the assumption.

(ⓐ) The result of $`T(u)` is the result of $`u` with $`τ` applied (an error is kept as it is), so it is determined by the result of $`u` alone. The two results are equal, so the results of $`T(u)` and $`T(v)` are equal as well.

(ⓑ) The result of $`u+r` is determined only by the result of $`u`, the result of $`r`, and the shape check of the addition, in that order. Replacing the result of $`u` by the equal result of $`v` leaves the rest of the computation the same, so the results are equal.

(ⓒ) $`l+u` looks at the result of $`l` first. _If $`l` fails with an error $`δ`,_ both $`l+u` and $`l+v` end with $`\mathrm{error}(δ)` without looking at the right. _If $`l` returns a matrix $`a`,_ the computation goes on to the results of $`u` and $`v`, which are equal, so the rest of the computation is the same. □

The two cases of (ⓒ) correspond to the two additions posed in the introduction. The first case is $`(⟨B⟩+⟨D⟩)+T(T(x))`, whose left fails first. The left operand $`l=⟨B⟩+⟨D⟩` fails with $`\mathrm{mismatch}(2×3,\,3×1)` in every environment, and $`(⟨B⟩+⟨D⟩)+x`, with the two transposes on the right erased, ends with the same error. The right is never evaluated, so how we rewrote it cannot show up in the result. The second case is $`⟨B⟩+T(T(x))`. In $`ρ_D` the left $`l=⟨B⟩` gives $`B` and the right $`T(T(x))` gives $`τ(τ(D))=D`. 2×3 and 3×1 differ in both axes, so the result is $`\mathrm{mismatch}(2×3,\,3×1)`. With the two transposes erased, $`⟨B⟩+x` adds $`B` and $`D` and gives the same error. The right results agree, so the whole results agree. The table collects this expression before and after the rewrite in both environments. $`B+A` has the entries $`1+A[i,j]`, so it is $`S`.

:::table +header
*
  * Expression
  * Result in $`ρ_A`
  * Result in $`ρ_D`
*
  * $`⟨B⟩+T(T(x))`
  * right side $`τ(τ(A))=A`, sum $`B+A=S`
  * right side $`τ(τ(D))=D`, $`\mathrm{mismatch}(2×3,\,3×1)`
*
  * $`⟨B⟩+x`
  * right side $`A`, sum $`B+A=S`
  * right side $`D`, $`\mathrm{mismatch}(2×3,\,3×1)`
:::

*Theorem 4.4 (Soundness of the rules).* If $`u⟶v` then $`u≈v`.

_Proof._ By rule induction on the derivation of $`u⟶v`. A derivation is a finite tree built from the four rules, so for each rule we may assume that the property holds for the conclusions of its premises (the induction hypotheses) and must show that it holds for the conclusion of the rule. This is the method that Chapter 3 used to prove the forward direction of Theorem 3.2.

_Case Pair._ The conclusion is $`T(T(d))⟶d`, and Lemma 4.3 gives $`T(T(d))≈d`.

_Case InT._ The induction hypothesis for the premise $`u⟶v` is $`u≈v`. Congruence fact (ⓐ) gives $`T(u)≈T(v)`.

_Case InL._ Applying (ⓑ) to the induction hypothesis $`u≈v` gives $`u+r≈v+r`.

_Case InR._ Applying (ⓒ) to the induction hypothesis $`u≈v` gives $`l+u≈l+v`. This case answers the question posed in the introduction: may we rewrite the right operand of an addition whose left operand fails first? If the left operand $`l` fails, both expressions end with that error; if it succeeds, the same left value is followed by right results that the induction hypothesis makes equal. □

Two corollaries follow from Theorem 4.4. First, $`≈` is defined by an equation, so it is reflexive, symmetric and transitive. Therefore if we use the rules several times to get $`u⟶^{*}v`, every step preserves the result and $`u≈v`. Here $`u⟶^{*}v` is a sequence of zero or more uses of the rules. With zero uses, $`u` and $`v` are the same expression and $`u≈u` is reflexivity. Second, we obtain the same conclusion from the context view. If $`u≈v`, then $`C[u]≈C[v]` for every context $`C`. The proof is induction on the structure of $`C`: if $`C=□` this is the assumption itself, and if $`C=T(C')`, $`C=C'+r` or $`C=l+C'`, we apply (ⓐ), (ⓑ) or (ⓒ), respectively, to the induction hypothesis. Applying this fact to Lemma 4.3 gives $`C[T(T(d))]≈C[d]` for every context $`C` and expression $`d`. Read through the context view, this is another way to state Theorem 4.4.

# Rules and equivalence in Lean
%%%
tag := "rules-in-lean"
%%%

In Lean the four rules correspond one to one to the constructors `pair`, `inT`, `inL` and `inR` of the inductive predicate `Rewrites`. This is the same form in which Chapter 3 wrote the evaluation judgment as an inductive predicate. A premise of a rule becomes an argument of the constructor, and the conclusion of the rule becomes the type that the constructor builds. Since `u` and `v` are determined by the type of the premise, we hide them in braces; the `r` of `inL` and the `l` of `inR` are expressions that do not occur in the premise, so they are explicit arguments.

```lean (name := Rewrites)
inductive Rewrites : Expr → Expr → Prop where
  | pair (d : Expr) : Rewrites (.trans (.trans d)) d
  | inT {u v : Expr} : Rewrites u v → Rewrites (.trans u) (.trans v)
  | inL {u v : Expr} (r : Expr) : Rewrites u v → Rewrites (.add u r) (.add v r)
  | inR (l : Expr) {u v : Expr} : Rewrites u v → Rewrites (.add l u) (.add l v)
```

Let us note why we write this predicate as a relation and not as a function. Chapter 3 wrote evaluation as rules in addition to a function in order to expose the _order and the premises_ of evaluation. The left-error rule does not demand a premise about the right operand, and the right-error rule demands the premise that the left succeeded. The rules of this chapter are a relation for a different reason. The rules do not fix the position to erase, so several steps are possible from one expression, and to prove once and for all, independently of the choice, that the meaning is preserved whichever position we pick, we need a relation, not a function. §5.1 defines a function that fixes the positions separately. A derivation written by hand is a term built by applying constructors, and Lean fills in the underscores from the form of the conclusion.

```lean (name := derivations)
example : Rewrites bigE sumExpr := .pair _

example : Rewrites (.add (.lit B) (.trans (.trans (.var "x")))) swapExpr :=
  .inR _ (.pair _)

example : Rewrites (.trans (.trans (.trans (.var "x")))) (.trans (.var "x")) := .pair _

example : Rewrites (.trans (.trans (.trans (.var "x")))) (.trans (.var "x")) :=
  .inT (.pair _)
```

The `.inR _ (.pair _)` of the second example is the second derivation of the previous section. The outer `.inR` takes the left expression as its argument (the underscore), and the inner `.pair` takes the expression to erase, $`d=x`, as its argument (the underscore). The last two examples are two different terms (`.pair _` and `.inT (.pair _)`) that prove the same judgment $`T(T(T(x)))⟶T(x)`, and both pass type checking. That is what it means to have two positions to erase.

Now let us move Theorem 4.4 into Lean. Lemma 4.3 comes first. The equation to obtain is `eval ρ (T (T d)) = eval ρ d`. A table after the code shows which line of the prose proof each Lean line corresponds to.

```lean (name := trans_trans)
theorem trans_trans (d : Expr) : Expr.trans (.trans d) ≈ d := by
  intro ρ
  simp only [eval]
  cases eval ρ d with
  | error δ => rfl
  | ok m =>
    change Except.ok (transpose (transpose m)) = Except.ok m
    rw [transpose_twice]
```

:::table +header
*
  * Prose proof of §4.3
  * Lean code
*
  * Take an arbitrary environment $`ρ`.
  * `intro ρ`
*
  * Use the evaluation equation for transposes twice.
  * `simp only [eval]`
*
  * Split into cases on the result of $`\mathrm{eval}\ ρ\ d`.
  * `cases eval ρ d with`
*
  * For an error, both sides are the same error.
  * `| error δ => rfl`
*
  * For a matrix $`m`, $`τ(τ(m))=m`.
  * `change …`, `rw [transpose_twice]`
:::

Three places in the table deserve attention. `simp only [eval]` unfolds `eval ρ (T (T d))` in the goal twice with the transpose equation, so that `eval ρ d` is wrapped in two layers of `do` blocks. `cases eval ρ d with` acts on a computed value, not on a variable, and replaces every occurrence of that expression in the goal at once by `Except.error δ` or `Except.ok m`. In the success branch, `change` restates the goal in a form we recognize. `change` is a tactic that only checks that the new goal is equal to the current goal by definition; here the check is the computation in which the nested `do` blocks reduce over `ok` to `ok (transpose (transpose m))`.

Each of the three congruence facts is the single line `simp only [eval, h ρ]`. This line unfolds `eval` in the goal and then uses `eval ρ u = eval ρ v`, obtained from the assumption, to replace `eval ρ u` by `eval ρ v` wherever it occurs, which makes the two sides equal. The two cases that the prose proof distinguished in (ⓒ) need no separate treatment in Lean. Unfolding `eval` in the two expressions leaves them different only at the one place where the result of `u` or `v` appears, and `h ρ` rewrites that place. When the left fails and the computation never reaches that place, the two expressions remain the same term anyway.

```lean (name := congr)
theorem congr_trans {u v : Expr} (h : u ≈ v) : Expr.trans u ≈ Expr.trans v := by
  intro ρ
  simp only [eval, h ρ]

theorem congr_addL {u v : Expr} (r : Expr) (h : u ≈ v) : Expr.add u r ≈ Expr.add v r := by
  intro ρ
  simp only [eval, h ρ]

theorem congr_addR (l : Expr) {u v : Expr} (h : u ≈ v) : Expr.add l u ≈ Expr.add l v := by
  intro ρ
  simp only [eval, h ρ]
```

In the proof of Theorem 4.4, the four branches that `induction h with` creates are the four cases of §4.3. Each branch is named after a constructor, and the induction hypothesis is received as `ih`. Each branch is one line that uses one of the facts above.

```lean (name := Rewrites_sound)
theorem Rewrites.sound {u v : Expr} (h : Rewrites u v) : u ≈ v := by
  induction h with
  | pair d => exact trans_trans d
  | inT _ ih => exact congr_trans ih
  | inL r _ ih => exact congr_addL r ih
  | inR l _ ih => exact congr_addR l ih
```

```lean -show
#guard observe ρD (.add (.lit B) (.trans (.trans (.var "x")))) ==
  .error (.shapeMismatch (2, 3) (3, 1))
#guard observe ρA (.add (.add (.lit B) (.lit D)) (.trans (.trans (.var "x")))) ==
  .error (.shapeMismatch (2, 3) (3, 1))
#guard observe ρA (.add (.add (.lit B) (.lit D)) (.var "x")) ==
  .error (.shapeMismatch (2, 3) (3, 1))
```

This completes the Lean counterpart of Theorem 4.4. From here on we leave the main line of the proof for a while and look in turn at tools for working with the rules: contexts and their equivalence, sequences of zero or more rule uses, expressions whose results diverge, inversion, wrongly written rules, and the dot notation that often trips up Lean proofs. The fragment below writes a context with one hole as an inductive type and defines $`C[u]` as `plug C u`.

```lean (name := Ctx)
inductive Ctx where
  | hole
  | trans (c : Ctx)
  | addL (c : Ctx) (r : Expr)
  | addR (l : Expr) (c : Ctx)

def plug : Ctx → Expr → Expr
  | .hole, u => u
  | .trans c, u => .trans (plug c u)
  | .addL c r, u => .add (plug c u) r
  | .addR l c, u => .add l (plug c u)
```

The next theorem is the "context view" fact of §4.2. Its proof moves the prose proof given there line by line, so repeating it in the main text would only add length; we put it in the fold below. The first direction is induction on the derivation of `Rewrites` and wraps the context in one more layer for each rule. The second direction is induction on the context and uses one constructor for each layer.

:::disclosure
Lean proof of the context-view fact (`rewrites_iff_ctx`)

This proof uses three tactics that the main text does not use. `constructor` splits `↔` into its two directions. `obtain` unpacks `∃` and `∧` to take out the context and the expression. `rintro` introduces and unpacks in one go, and removes the equations by substitution.

```lean
theorem rewrites_iff_ctx {u v : Expr} :
    Rewrites u v ↔ ∃ (C : Ctx) (d : Expr),
      u = plug C (.trans (.trans d)) ∧ v = plug C d := by
  constructor
  · intro h
    induction h with
    | pair d => exact ⟨.hole, d, rfl, rfl⟩
    | inT _ ih =>
      obtain ⟨C, d, hu, hv⟩ := ih
      exact ⟨.trans C, d, by rw [hu]; rfl, by rw [hv]; rfl⟩
    | inL r _ ih =>
      obtain ⟨C, d, hu, hv⟩ := ih
      exact ⟨.addL C r, d, by rw [hu]; rfl, by rw [hv]; rfl⟩
    | inR l _ ih =>
      obtain ⟨C, d, hu, hv⟩ := ih
      exact ⟨.addR l C, d, by rw [hu]; rfl, by rw [hv]; rfl⟩
  · rintro ⟨C, d, rfl, rfl⟩
    induction C with
    | hole => exact .pair d
    | trans c ih => exact .inT ih
    | addL c r ih => exact .inL r ih
    | addR l c ih => exact .inR l ih
```

The last example reads the second derivation of §4.2 through a context. It is $`C=⟨B⟩+□`, $`d=x`.

```lean
example : ∃ (C : Ctx) (d : Expr),
    Expr.add (.lit B) (.trans (.trans (.var "x"))) = plug C (.trans (.trans d)) ∧
    swapExpr = plug C d := ⟨.addR (.lit B) .hole, .var "x", rfl, rfl⟩
```
:::

The corollary in the context version and the soundness of sequences of zero or more rule uses have the same form as Theorem 4.4. `congr_ctx` is induction on the context. `Steps` is an inductive predicate with a reflexive branch and a branch in which "a sequence follows one rule step", and `Steps.sound` combines Theorem 4.4 with transitivity by induction on the length of the sequence. The homework problems [C05-REACH](chapter-05/index.html#C05-REACH) and [C04-WRAP](chapter-04/index.html#C04-WRAP) use `Steps`.

```lean (name := congr_ctx)
theorem congr_ctx (C : Ctx) {u v : Expr} (h : u ≈ v) : plug C u ≈ plug C v := by
  induction C with
  | hole => exact h
  | trans c ih => exact congr_trans ih
  | addL c r ih => exact congr_addL r ih
  | addR l c ih => exact congr_addR l ih
```

```lean (name := Steps)
inductive Steps : Expr → Expr → Prop where
  | refl (e : Expr) : Steps e e
  | step {u v w : Expr} : Rewrites u v → Steps v w → Steps u w

theorem Steps.sound {u v : Expr} (h : Steps u v) : u ≈ v := by
  induction h with
  | refl e => exact equiv_refl e
  | step r _ ih => exact equiv_trans r.sound ih
```

Let us check in Lean the expression $`T(T(x))+T(T(y))`, whose results diverged in §4.2. The statement `two_results_differ`, that the one-step results are different expressions, is proved by `intro h; cases h`. The left operands of the two additions are `.var` and `.trans`, different constructors, so a case analysis of the equation leaves no case. The last two examples are `Steps` terms in which both paths reach $`x+y` after two steps. For this expression the two diverging paths meet again, but that is not a theorem about rewriting systems in general (§5.3).

```lean (name := two_results)
def twoPairs : Expr := .add (.trans (.trans (.var "x"))) (.trans (.trans (.var "y")))

example : Rewrites twoPairs (.add (.var "x") (.trans (.trans (.var "y")))) :=
  .inL _ (.pair _)

example : Rewrites twoPairs (.add (.trans (.trans (.var "x"))) (.var "y")) :=
  .inR _ (.pair _)

theorem two_results_differ :
    Expr.add (.var "x") (.trans (.trans (.var "y"))) ≠
      Expr.add (.trans (.trans (.var "x"))) (.var "y") := by
  intro h
  cases h

example : Steps twoPairs (.add (.var "x") (.var "y")) :=
  .step (.inL _ (.pair _)) (.step (.inR _ (.pair _)) (.refl _))

example : Steps twoPairs (.add (.var "x") (.var "y")) :=
  .step (.inR _ (.pair _)) (.step (.inL _ (.pair _)) (.refl _))
```

One more lemma is useful when designing rules: no rule applies to a leaf. The left sides of the rules have only the forms `.trans (.trans d)`, `.trans u`, `.add u r` and `.add l u`, and none of them matches a variable, so a case analysis of `h : Rewrites (.var x) v` leaves no case at all. `nomatch h` writes this in one line. It plays the same role as the inversion rules of Section 9.4 of the _Hitchhiker’s Guide_. Inversion is a tool for reading backwards in which forms a judgment can hold, and we use it to prove "this expression cannot be rewritten any further". Exercise [C04-CONTEXT](chapter-04/index.html#C04-CONTEXT) (Reading through contexts) uses this method on $`T(x)+T(y)`.

```lean (name := leaf_stuck)
theorem leaf_stuck (x : String) (v : Expr) : ¬ Rewrites (.var x) v :=
  fun h => nomatch h
```

Inversion is not only useful at leaves. For an expression that starts with a transpose, only two judgments can apply. If the rule Pair was used, then $`u` itself is $`T(d)` and the result is $`d`. If the rule InT was used, the result is $`T(w)` with $`u⟶w`. `rewrites_trans_inv` writes these two choices as one disjunctive proposition. The proof keeps only the two constructors with `cases h` and gives the evidence directly in each case. Note that the `pair` branch writes `_` instead of naming `d`. This is because `cases`, while solving the index $`v=d`, merges `d` into `v`.

```lean (name := rewrites_trans_inv)
theorem rewrites_trans_inv {u v : Expr} (h : Rewrites (.trans u) v) :
    (∃ d, u = .trans d ∧ v = d) ∨ (∃ w, v = .trans w ∧ Rewrites u w) := by
  cases h with
  | pair _ => exact .inl ⟨_, rfl, rfl⟩
  | inT h₁ => exact .inr ⟨_, rfl, h₁⟩
```

Using inversion repeatedly, we can prove that rewriting $`T(T(T(x)))` in one step gives only $`T(x)`, whatever position is erased. The proof is a case analysis that applies inversion three times. If the first inversion gives Pair, the result is $`T(x)`; if it gives InT, a second inversion on $`T(T(x))` splits in the same way, and its InT case leads to a third inversion on $`T(x)`. In the third, Pair would demand $`x=T(d)`, which is impossible, and InT would demand $`x⟶w`, which the leaf lemma rules out. The proof is long, so we put it in the fold below. Having only one result is special to this expression; for expressions such as $`T(T(x))+T(T(y))` the result depends on the position.

:::disclosure
Lean proof that one step has only one result (`three_unique`)

`rcases` splits a disjunction (`∨`) and unpacks an existential (`∃`) in one go.

```lean
theorem three_unique (v : Expr)
    (h : Rewrites (.trans (.trans (.trans (.var "x")))) v) : v = .trans (.var "x") := by
  rcases rewrites_trans_inv h with ⟨d, hd, rfl⟩ | ⟨w, rfl, h₁⟩
  · cases hd; rfl
  · rcases rewrites_trans_inv h₁ with ⟨d, hd, rfl⟩ | ⟨w₂, rfl, h₂⟩
    · cases hd; rfl
    · rcases rewrites_trans_inv h₂ with ⟨d, hd, rfl⟩ | ⟨w₃, rfl, h₃⟩
      · cases hd
      · exact (leaf_stuck _ _ h₃).elim
```
:::

Lean also catches a wrongly written rule. `BadRewrites` below is the slip seen in §4.2: the judgment with $`T(d)⟶d` in place of Pair. Assume the statement that this judgment is sound, "`u ≈ v` for every `BadRewrites u v`", and apply it to the single rule with $`d=x`; we get the equivalence of `x` and `T(x)`. Observing the two expressions in $`ρ_A` gives the different shapes 2×3 and 3×2, and `decide` derives a contradiction. The slip is caught exactly where the Pair case of Theorem 4.4 needs Lemma 4.3.

```lean (name := badPair)
inductive BadRewrites : Expr → Expr → Prop where
  | pair (d : Expr) : BadRewrites (.trans d) d

theorem BadRewrites.not_sound : ¬ ∀ {u v : Expr}, BadRewrites u v → u ≈ v := by
  intro h
  exact not_equiv_of_observe (ρ := ρA) (by decide) (h (BadRewrites.pair (.var "x")))
```

Finally, writing Lean proofs, one often trips over the dot notation. If both sides of `≈` are expressions that start with a dot, such as `.trans (.trans d)` or `.var x`, Lean cannot determine the type of the two sides. The actual error is “Invalid dotted identifier notation: The expected type of `.trans` could not be determined”. Writing `Expr.` on one side to announce the type solves it. That is why `congr_trans` and `trans_trans` above start with `Expr.trans …`. On the other hand, `≈` is `HasEquiv.Equiv` and `Equiv` is defined as `∀ ρ, …`, yet `intro ρ` works immediately: this tactic unfolds the goal through the definitions and introduces an environment.

# Strange but interesting equivalences
%%%
tag := "strange-equivalences"
%%%

To show how a definition behaves at the extremes, Section 10.1 of the _Hitchhiker’s Guide_ lists four "bizarre but interesting" Hoare triples. Let us test Definition 4.1 in the same way. Before reading on, predict on paper whether each of the four statements below is true or false, and write down your reason in one line each.

1. $`T(⟨B⟩+⟨D⟩)≈⟨B⟩+⟨D⟩`
1. $`x+⟨B⟩≈⟨B⟩+x`
1. $`T(x)+T(y)≈T(x+y)`
1. $`⟨Z_{0×3}⟩≈⟨Z_{0×0}⟩`　($`Z_{r×c}` is an $`r×c` matrix. With 0 rows it has no entries at all.)

*1 is true.* $`B` is 2×3 and $`D` is 3×1, so $`⟨B⟩+⟨D⟩` fails with $`\mathrm{mismatch}(2×3,\,3×1)` in every environment. A transpose passes this error on unchanged, so $`T(⟨B⟩+⟨D⟩)` gives the same error. The two expressions give the same result in every $`ρ`. The general rule $`T(d)⟶d`, which erases a single transpose, is wrong, but it happens to hold for an expression that always fails. In Lean, unfolding the definitions turns both sides into the same expression, so the proof is `rfl`.

```lean (name := strange1)
theorem strange1 :
    Expr.trans (.add (.lit B) (.lit D)) ≈ Expr.add (.lit B) (.lit D) :=
  fun _ => rfl
```

*2 is false.* §4.1 has already shown this. In an environment where the value of $`x` is 2×3 the two expressions give the same sum, but in $`ρ_D` the pair of shapes in the error is swapped. Having the same value and having the same result are different facts.

*3 is false.* Start with the counterexample. In $`ρ_A`, $`x=A` and $`y=D`. On the left, in $`T(x)+T(y)`, $`T(A)` is 3×2 and $`T(D)` is 1×3, so the addition fails with $`\mathrm{mismatch}(3×2,\,1×3)`. On the right, in $`T(x+y)`, the inner sum $`A+D` fails with $`\mathrm{mismatch}(2×3,\,3×1)` and the transpose passes this error on unchanged. Both expressions fail, but with different errors, so equivalence in all environments is false.

```lean (name := strange3)
def distLeft : Expr := .add (.trans (.var "x")) (.trans (.var "y"))
def distRight : Expr := .trans (.add (.var "x") (.var "y"))

theorem not_equiv_dist : ¬ distLeft ≈ distRight :=
  not_equiv_of_observe (ρ := ρA) (by decide)
```

This counterexample does not arise for every input, though. Three different things happen, depending on the input. The table below summarizes them with three inputs.

:::table +header
*
  * Input ($`x`, $`y`)
  * $`T(x)+T(y)`
  * $`T(x+y)`
  * Outcome
*
  * $`A`, $`B` (both 2×3)
  * success, $`[[−1,2],[0,3],[1,4]]`
  * success, $`[[−1,2],[0,3],[1,4]]`
  * same value
*
  * 2×2, 3×3
  * $`\mathrm{mismatch}(2×2,\,3×3)`
  * $`\mathrm{mismatch}(2×2,\,3×3)`
  * same error
*
  * $`A`, $`D`
  * $`\mathrm{mismatch}(3×2,\,1×3)`
  * $`\mathrm{mismatch}(2×3,\,3×1)`
  * different errors
:::

_When the shapes agree, both succeed with the same value._ Take $`A` and $`B`. $`τ(A)=[[−2,1],[−1,2],[0,3]]`, and $`τ(B)` is 3×2 with every entry 1. Their sum is $`[[−1,2],[0,3],[1,4]]`, which equals $`T(A+B)=τ(S)`. Let us carry this over to a general shape. If the values of $`x` and $`y` are both $`r×c`, both expressions succeed. On the left, $`τ(x)` and $`τ(y)` are both $`c×r`, so the addition succeeds and gives $`c×r`. On the right, $`x+y` is $`r×c` and its transpose is $`c×r`. The two shapes agree, so it remains to look at the entries. At every valid coordinate $`0≤i<c`, $`0≤j<r`, the left is $`τ(x)[i,j]+τ(y)[i,j]=x[j,i]+y[j,i]` and the right is $`τ(x+y)[i,j]=(x+y)[j,i]=x[j,i]+y[j,i]`. The two values are equal. If one axis is 0 there is no coordinate to check, but the shapes agree, so the two values are still equal.

_When the shapes differ, both fail._ Transposition is a one-to-one correspondence that swaps rows and columns, so if the shapes of $`x` and $`y` differ, the shapes of $`τ(x)` and $`τ(y)` differ as well. So the addition on the left fails, and the inner sum $`x+y` on the right fails too. Let us write down the errors. Let the shape of $`x` be $`p=(r,c)` and the shape of $`y` be $`q`, and write $`p^{⊤}=(c,r)`. The left fails with $`\mathrm{mismatch}(p^{⊤},q^{⊤})` and the right with $`\mathrm{mismatch}(p,q)`. In both, the shape of the left operand comes first; only the rows and columns of each shape are swapped. For $`A` and $`D` we have $`p=(2,3)` and $`q=(3,1)`, so the left gives $`((3,2),(1,3))` and the right gives $`((2,3),(3,1))`.

_Still, the errors can be the same._ If $`p^{⊤}=p` and $`q^{⊤}=q`, that is, if each input is square, the two errors are the same. The second row of the table is an example: for 2×2 and 3×3 both sides give $`\mathrm{mismatch}(2×2,\,3×3)`. If at least one input is not square, the errors differ.

```lean
def sq2 : Matrix := ⟨2, 2, fun _ _ => 1⟩
def sq3 : Matrix := ⟨3, 3, fun _ _ => 1⟩

#guard observe (inputs sq2 sq3) distLeft == .error (.shapeMismatch (2, 2) (3, 3))
#guard observe (inputs sq2 sq3) distRight == .error (.shapeMismatch (2, 2) (3, 3))
#guard observe ρA distLeft == .error (.shapeMismatch (3, 2) (1, 3))
#guard observe ρA distRight == .error (.shapeMismatch (2, 3) (3, 1))
#guard observe (inputs A B) distLeft == observe (inputs A B) distRight
#guard observe (inputs A B) distRight == .ok ((3, 2), [[-1, 2], [0, 3], [1, 4]])
```

In conclusion: on inputs where they succeed the two expressions give the same value, but among the inputs where they fail there are environments where the errors differ, and one such environment is enough to make the equivalence false. The plausible "distribute the transpose" optimization is not justified under Definition 4.1, because the definition promises even the shapes in which an error is reported, not only equal values.

*4 is false.* With 0 rows a matrix has no entries, but its number of columns is part of the value. If we print only `toRows`, both matrices show as an empty list and read like the same value. But Definition 4.1 compares both axes and the whole entry function, and the two shapes differ (3 columns against 0). A context tells them apart as well. $`⟨Z_{0×3}⟩+⟨Z_{0×3}⟩` succeeds with a $`0×3` matrix because both axes agree, but $`⟨Z_{0×3}⟩+⟨Z_{0×0}⟩` fails with $`\mathrm{mismatch}(0×3,\,0×0)` because the numbers of columns differ: $`3≠0`. Even when the value is empty, the shape decides whether an addition succeeds.

```lean (name := zeroRows)
def Z03 : Matrix := ⟨0, 3, fun i _ => i.elim0⟩
def Z00 : Matrix := ⟨0, 0, fun i _ => i.elim0⟩

theorem not_equiv_zero : ¬ Expr.lit Z03 ≈ Expr.lit Z00 :=
  not_equiv_of_observe (ρ := ρA) (by decide)
```

```lean -show
example : Chapter04.swapExpr = Chapter02.swapExpr := rfl
example : Chapter04.Z03 = Chapter02.Z03 := rfl
example : Chapter04.Z00 = Chapter02.Z00 := rfl

#guard toRows Z03 == toRows Z00
#guard observe ρA (.add (.lit Z03) (.lit Z03)) == .ok ((0, 3), [])
#guard observe ρA (.add (.lit Z03) (.lit Z00)) == .error (.shapeMismatch (0, 3) (0, 0))
```

The lesson of the four statements is that Definition 4.1 is not a relation that compares only values. It also compares whether there is an error, the order of the shapes that the error names, and the shape of an empty matrix. This strictness is exactly as strong as "the same down to the first error", which the question at the start of the book demands.

# Lean constructs introduced in this chapter
%%%
tag := "constructs-equivalence"
%%%

As in Section 6.8 of the _Hitchhiker’s Guide_, we list only names and one-line descriptions, grouped by kind. Constructs used in the previous chapters are not explained again. These are the data type `inductive`, recursion by pattern matching, `abbrev` and `rw` of Chapter 1, and the inductive predicates, `induction … with`, `cases`, `cases h : … with`, `by_cases`, `simp only`, `exact`, `intro`, the logical symbols `∀`, `↔`, `∧` and `∃`, the projections `.1` and `.2`, the existential evidence `⟨R, h⟩`, and `▸` of Chapters 2 and 3.

:::table +header
*
  * Kind
  * Name
  * One-line description
*
  * declaration
  * `instance : HasEquiv Expr`
  * Connects `Equiv` to the core class `HasEquiv` so that we can write `≈`.
*
  * tactic
  * `change`
  * Restates the goal in a form that is the same by definition. Used before `rw`, which does not unfold definitions.
*
  * tactic
  * `cases eval ρ d with`
  * Splits into cases on the result of a computed value; every occurrence of the same expression in the goal changes.
*
  * tactic
  * `nomatch h`
  * Derives a contradiction, with no cases, from an assumption that matches no constructor.
*
  * tactic
  * `decide`, `unfold`, `fail_if_success`
  * Checks a decidable proposition by computation, unfolds definitions, and pins a tactic that is expected to fail.
*
  * definition and theorem
  * `Except.map`
  * Applies a function only to a successful value and keeps an error as it is; the evaluation equation of transposes.
*
  * definition and theorem
  * `∨`, `.inl`, `.inr`
  * Disjunctive proposition, used in the statement of `rewrites_trans_inv`. `.inl` and `.inr` choose a side of `∨`.
*
  * command
  * `#print axioms`
  * Shows the axioms that a theorem relies on.
:::

Some places use the tools of the earlier chapters more widely. The existential evidence `⟨R, h⟩` of Chapter 3 grows, in `rewrites_trans_inv`, into `⟨w, h₁, h₂⟩`, which holds a witness and several pieces of evidence. The context with a hole, `Ctx`, and `plug` are definitions of this chapter, built with the data types and the recursion by pattern matching of Chapter 1.

This table contains only what the code in the main text uses for the first time. The two proofs folded in §4.4 use `constructor` (splits `↔` into two directions), `obtain` and `rintro` (unpack existential propositions and conjunctions, and substitute), and `rcases` (splits `∨` and unpacks `∃` in one go); the first paragraph of each fold describes their roles. These are the tools that _take apart_ existential and disjunctive propositions.

The last command checks which axioms the central theorem of this chapter relies on. The line below corresponds to Theorem 4.4.

```lean (name := axioms)
#print axioms Rewrites.sound
```

```leanOutput axioms
'Chapter04.Rewrites.sound' depends on axioms: [propext, Quot.sound]
```

The output reports that `Rewrites.sound` relies on `propext` and `Quot.sound`. Both are standard axioms of the Lean core (they come from propositional extensionality and function extensionality). If a `sorry` remained in a proof, `sorryAx` would appear in this list.

The practice problems of this chapter are in the [Exercises](chapter-04/index.html#ch04-exercises) and [Homework](chapter-04/index.html#ch04-homework) sections.

# Exercises
%%%
tag := "ch04-exercises"
number := false
%%%

These are hand calculations, counterexamples and short Lean proofs that use the definitions of the main text directly. Write on paper first, before you solve them in Lean. Copying a starter file and running the checker work as described at the head of the [Chapter 1 exercises](chapter-01/index.html#ch01-exercises).

## C04-CONTEXT · Reading through contexts
%%%
tag := "C04-CONTEXT"
%%%

§4.2 reads a rule derivation as a pair of a context $`C` and an expression $`d`. Find these pairs yourself for two expressions other than the examples in the main text.

1. In $`T(⟨B⟩+T(T(x)))` the pair to erase is inside the right operand of the addition, and the whole addition sits under one layer of transpose. Choose the context `ctxN` and the expression `dN` (`ex2a`), and write the derivation term of the same judgment as well (`ex2a_rewrites`).
1. $`T(T(y))+T(T(T(x)))` has three positions where a rule applies. For each position write the pair of a context and an expression (`ctxL` and `dL`, `ctxR` and `dR`, `ctxI` and `dI`) (`ex2b`), and count how many different expressions result after one step. The two positions on the right give the same expression (`ex2b_same`), and the position on the left gives a different one (`ex2b_differ`).
1. $`T(x)+T(y)` cannot be rewritten in any way. Show this by inversion (`ex2c`).

```
cp -n exercises/04/C04-CONTEXT.lean MyC04Context.lean
python3 check_exercise.py C04-CONTEXT MyC04Context.lean
```

[Solution](chapter-04/index.html#sol-C04-CONTEXT)

:::disclosure
Hint 1 · From the root to the hole

A context is the path from the root down to the hole. In $`T(⟨B⟩+T(T(x)))` the path goes through one layer of transpose, then into the right of the addition, then to the hole.
:::

:::disclosure
Hint 2 · Inversion twice

Take the assumption with `intro h` (`v` is already an argument of the theorem). The first `cases h` rules out `pair`, because the root of the left side is an addition, and leaves only `inL` and `inR`. One more `cases` inside rules out `pair` again, because the child of $`T(x)` or $`T(y)` is a variable.
:::

## C04-PROBE · Inputs that expose a defect
%%%
tag := "C04-PROBE"
%%%

The candidate `dupLeft` copies the left expression into the right place of an addition. For the addition $`x+y`, choose one $`y` for which this defect shows as a difference in entries, and one for which it shows as a disappearing error. $`x` is always $`A`. In the starter file, `trial y` is the pair of observations of the original expression and of the result of `dupLeft` in the same environment.

```
def dupLeft : Expr → Expr
  | .add l _ => .add l l
  | e => e
```

1. Choose `sameShapeY` so that the original expression and the result of `dupLeft` both succeed with the same shape but different entries. Write the rows of both results on paper, then prove `ex3a`.
1. Choose `badShapeY` so that the original expression gives an error but the result of `dupLeft` succeeds (`ex3b`). $`y` itself evaluates successfully; the error comes from the shape check of the addition that receives the two values.

```
cp -n exercises/04/C04-PROBE.lean MyC04Probe.lean
python3 check_exercise.py C04-PROBE MyC04Probe.lean
```

[Solution](chapter-04/index.html#sol-C04-PROBE)

:::disclosure
Hint · What the two candidates compute

After `dupLeft` the expression is $`x+x`. When do $`A+y` and $`A+A` succeed with the same shape, and when does only one of them succeed?
:::

# Homework
%%%
tag := "ch04-homework"
number := false
%%%

These problems extend the language and the rules. Copying a starter file and checking it work as in the exercises.

## C04-WRAP · Two transposes around every variable
%%%
tag := "C04-WRAP"
%%%

`wrapVars` wraps every variable leaf in two transposes, turning it into $`T(T(x))`.

1. Show with `Steps` that the result comes back to the original expression (`wrap_steps`). The starter file gives `steps_trans_congr` and `steps_add_congr`, which state the same as two lemmas of [C05-REACH](chapter-05/index.html#C05-REACH).
1. The semantic equivalence `wrap_equiv` follows from that result. Write in one sentence what happened, in the language of the rules.

```
cp -n exercises/04/C04-WRAP.lean MyC04Wrap.lean
python3 check_exercise.py C04-WRAP MyC04Wrap.lean
```

[Solution](chapter-04/index.html#sol-C04-WRAP)

:::disclosure
Hint · The variable branch

In the variable branch, the sequence `.step (.pair _) (.refl _)`, which uses Pair once, is enough. In the other branches, put the induction hypotheses into the given lemmas.
:::

# Solutions
%%%
tag := "ch04-solutions"
number := false
%%%

## C04-CONTEXT · Reading through contexts
%%%
tag := "sol-C04-CONTEXT"
%%%

In $`T(⟨B⟩+T(T(x)))` the hole is inside the right of the addition, with one layer of $`T` above it: $`C=T(⟨B⟩+□)` and $`d=x`. The derivation term is `.inT (.inR _ (.pair _))`. Reading the context from the outside in (transpose, right of the addition, hole) mirrors stacking the rules from the inside out.

There are three positions. The left pair has $`C=□+T(T(T(x)))` and $`d=y`. In the three layers on the right, the outer pair has $`C=T(T(y))+□` and $`d=T(x)`, and the pair one layer further in has $`C=T(T(y))+T(□)` and $`d=x`. The last two give the same expression $`T(T(y))+T(x)` after one step, and the left pair gives a different expression, $`y+T(T(T(x)))`. So there are 2 different expressions after one step. Three positions but only two results: this is the distinction between "derivations" and "results" from §4.2.

For $`T(x)+T(y)`, the first `cases h` rules out `pair`, because the root of the left side is an addition, and leaves only `inL` and `inR`. In the second `cases`, `pair` is ruled out because the child of $`T(x)` or $`T(y)` is a variable, and the remaining `inT` demands $`x⟶v`, which does not hold at a leaf (`leaf_stuck`).

```lean -keep
def nested : Expr := .trans (.add (.lit B) (.trans (.trans (.var "x"))))

def ctxN : Ctx := .trans (.addR (.lit B) .hole)
def dN : Expr := .var "x"

theorem ex2a : nested = plug ctxN (.trans (.trans dN)) ∧
    Expr.trans (.add (.lit B) (.var "x")) = plug ctxN dN := ⟨rfl, rfl⟩

theorem ex2a_rewrites : Rewrites nested (.trans (.add (.lit B) (.var "x"))) :=
  .inT (.inR _ (.pair _))

def pairs3 : Expr :=
  .add (.trans (.trans (.var "y"))) (.trans (.trans (.trans (.var "x"))))

def ctxL : Ctx := .addL .hole (.trans (.trans (.trans (.var "x"))))
def dL : Expr := .var "y"

def ctxR : Ctx := .addR (.trans (.trans (.var "y"))) .hole
def dR : Expr := .trans (.var "x")

def ctxI : Ctx := .addR (.trans (.trans (.var "y"))) (.trans .hole)
def dI : Expr := .var "x"

theorem ex2b : pairs3 = plug ctxL (.trans (.trans dL)) ∧
    pairs3 = plug ctxR (.trans (.trans dR)) ∧
    pairs3 = plug ctxI (.trans (.trans dI)) := ⟨rfl, rfl, rfl⟩

theorem ex2b_same : plug ctxR dR = plug ctxI dI := rfl

theorem ex2b_differ : plug ctxL dL ≠ plug ctxR dR := by
  intro h
  cases h

theorem ex2c (v : Expr) :
    ¬ Rewrites (.add (.trans (.var "x")) (.trans (.var "y"))) v := by
  intro h
  cases h with
  | inL _ h' =>
    cases h' with
    | inT h'' => exact leaf_stuck _ _ h''
  | inR _ h' =>
    cases h' with
    | inT h'' => exact leaf_stuck _ _ h''
```

## C04-PROBE · Inputs that expose a defect
%%%
tag := "sol-C04-PROBE"
%%%

For $`y=B` the original expression is $`A+B` (rows $`[[−1,0,1],[2,3,4]]`) and the result of `dupLeft` is $`A+A` (rows $`[[−4,−2,0],[2,4,6]]`). Both succeed as 2×3 and differ only in the entries.

For $`y=D`, $`x` and $`y` both succeed and give $`A` (2×3) and $`D` (3×1). The error of the original expression comes from the shape check of the parent addition that receives the two values: $`\mathrm{mismatch}(2×3,\,3×1)`. `dupLeft` puts $`x` in the right place of the parent and builds $`A+A`, so this check passes. What the defect hides is not "an error of the right expression" but the shape mismatch of the two operands.

```lean -keep
def dupLeft : Expr → Expr
  | .add l _ => .add l l
  | e => e

def probeAdd : Expr := .add (.var "x") (.var "y")

def trial (y : Matrix) : Observation × Observation :=
  (observe (inputs A y) probeAdd, observe (inputs A y) (dupLeft probeAdd))

def valuesDiffer : Observation × Observation → Bool
  | (.ok (a, es), .ok (b, fs)) => a == b && es != fs
  | _ => false

def errorDisappears : Observation × Observation → Bool
  | (.error _, .ok _) => true
  | _ => false

def sameShapeY : Matrix := B

theorem ex3a : valuesDiffer (trial sameShapeY) = true := by decide

def badShapeY : Matrix := D

theorem ex3b : errorDisappears (trial badShapeY) = true := by decide
```

## C04-WRAP · Two transposes around every variable
%%%
tag := "sol-C04-WRAP"
%%%

In the expression with $`T(T(x))` around every variable, using `pair` once at each variable place, with a context $`C` and $`d=x`, gives the original expression. Seen only through meaning, `trans_trans` is used at each variable; in the language of the rules, Pair is used as many times as there are variables.

```lean -keep
def wrapVars : Expr → Expr
  | .lit m => .lit m
  | .var x => .trans (.trans (.var x))
  | .trans e => .trans (wrapVars e)
  | .add l r => .add (wrapVars l) (wrapVars r)

theorem steps_trans_congr {u v : Expr} (h : Steps u v) :
    Steps (.trans u) (.trans v) := by
  induction h with
  | refl _ => exact .refl _
  | step r _ ih => exact .step (.inT r) ih

theorem steps_add_congr {l l' r r' : Expr} (hl : Steps l l') (hr : Steps r r') :
    Steps (.add l r) (.add l' r') := by
  induction hl with
  | refl l =>
    induction hr with
    | refl _ => exact .refl _
    | step s _ ih => exact .step (.inR l s) ih
  | step s _ ih => exact .step (.inL r s) ih

theorem wrap_steps (e : Expr) : Steps (wrapVars e) e := by
  induction e with
  | lit m => exact .refl _
  | var x => exact .step (.pair _) (.refl _)
  | trans c ih => exact steps_trans_congr ih
  | add l r ihL ihR => exact steps_add_congr ihL ihR

theorem wrap_equiv (e : Expr) : wrapVars e ≈ e := (wrap_steps e).sound
```


```lean -show
end Chapter04
```
