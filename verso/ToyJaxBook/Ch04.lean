import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Ch02

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Optimization and Semantic Equivalence" =>
%%%
tag := "ch03"
file := "chapter-03"
%%%

:::chapterGuide
*In this chapter.* Define semantic equivalence over values and first errors, prove soundness of pair-erasure rewrite rules, and verify that the one-pass optimizer `opt` preserves meaning and removes every adjacent pair.

*Prerequisites.* Chapter 2 evaluation rules, `eval`, and structural induction on expressions.

*Next.* Chapter 4 introduces the stack machine and instruction sequences that serve as the compiler target.
:::

*Lean 4* · [ToyJaxBook.Core.Ch03](lean/Ch03.html) (rewriting and optimizer) · [All Lean sources](lean/index.html)

Look again at the expression $`E=T(T(x+⟨B⟩))` that Chapter 2 evaluated. If $`x` holds the matrix $`A`, then $`E` transposes the sum $`S=A+B` twice and returns $`S`. If $`x` holds $`D`, the inner addition fails because the shapes do not match, and that error passes through both transposes unchanged. The expression $`x+⟨B⟩`, which drops the two outer $`T`s, behaves exactly the same on both inputs. May a compiler, then, replace $`E` by $`x+⟨B⟩` before it sees any input? In general, may it erase $`T(T(e))` to $`e`? Equal values are not enough. On an input where the addition fails, the same error must come out as well, and the claim must still hold when the erased spot sits inside a larger addition.

If the evaluation of Chapters 1 and 2 is an idealized interpreter, then the rewrite rules that answer this question are an idealized optimizer. The interpreter takes one expression and one input and returns a value or the first error. The optimizer rewrites the form of an expression before it sees any input. When you close this chapter you should be able to state, for a given transformation, "is the meaning preserved?" and "are the double transposes gone?" as two separate claims with two separate proofs. Concretely, you will prove Theorem 3.6, which says that the optimizer that erases pairs of transposes preserves the value and the first error in every environment, and Theorem 3.8, which says that its output contains no pair of adjacent transposes.

```lean -show
namespace Chapter03

open Chapter01 (Matrix shape transpose transpose_twice sample column view toRows)
open Chapter01 (scaleMatrix)
open Chapter02 (Expr Env eval inputs observe Observation EvalError SExpr seval)
```

# What we take from the earlier chapters
%%%
tag := "ch03-prev"
number := false
%%%

To follow the question by calculation we need a few results of Chapters 1 and 2. A matrix value $`m` consists of a number of rows $`r`, a number of columns $`c`, and an integer $`m[i,j]` for every coordinate with $`0≤i<r` and $`0≤j<c`. We write its shape as $`r×c`. The transpose $`τ(m)` swaps rows and columns: its shape is $`c×r` and $`τ(m)[i,j]=m[j,i]`. The matrix law of Chapter 1 is $`τ(τ(m))=m`. Swapping twice puts both axes back in place, and the coordinate $`(i,j)` goes to $`(j,i)` and back to $`(i,j)`. This chapter cites the law as the Lean theorem `transpose_twice`. The matrices in our examples are $`A` and $`D` from Chapter 1, $`B` added in Chapter 2, and $`S`, which is $`A+B`.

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
example : Chapter03.A = Chapter02.A := rfl
example : Chapter03.B = Chapter02.B := rfl
example : Chapter03.D = Chapter02.D := rfl
example : Chapter03.ρA = Chapter02.ρA := rfl
example : Chapter03.ρD = Chapter02.ρD := rfl
example : Chapter03.sumExpr = Chapter02.sumExpr := rfl
example : Chapter03.bigE = Chapter02.bigE := rfl

#guard view A == ((2, 3), [[-2, -1, 0], [1, 2, 3]])
#guard view D == ((3, 1), [[2], [1], [0]])
#guard view B == ((2, 3), [[1, 1, 1], [1, 1, 1]])
#guard observe ρA sumExpr == .ok ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard observe ρA (.trans sumExpr) == .ok ((3, 2), [[-1, 2], [0, 3], [1, 4]])
#guard observe ρA bigE == .ok ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard observe ρD sumExpr == .error (.shapeMismatch (3, 1) (2, 3))
#guard observe ρD bigE == .error (.shapeMismatch (3, 1) (2, 3))
```

An evaluation result is $`\mathrm{ok}(m)` or $`\mathrm{error}(\mathrm{mismatch}(p,q))`. Here $`p` and $`q` are the shapes of the two operands that could not be added, the left shape first. Chapter 2 wrote evaluation as eight rules (Definition 2.1) and proved that the results these rules justify are exactly the results of the function `eval ρ e` (Theorem 2.2). The eight rules are one for literals, one for variables, two for transposes (the child succeeds, or fails), and four for additions (the left fails; the left succeeds and the right fails; both axes agree and the addition succeeds; an axis differs and it fails). This chapter uses four equations of the function. Each proof is `rfl`, because unfolding the definitions turns both sides into the same term.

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

The $`ρ_D` column is a different kind of test. In $`ρ_D` no value comes out; the error $`\mathrm{mismatch}(3×1,\,2×3)` made by the inner addition passes through the two transposes. The expression $`x+⟨B⟩` gives the same error. Had we compared only inputs that produce values, this environment would never have entered the test. So the definition of "the same" must cover the case where both expressions give an error, and it must say how much of the error has to agree. §3.1 settles this.

Placing the rewritten expression inside a larger addition raises one more question. In $`⟨B⟩+T(T(x))` the left operand $`⟨B⟩` succeeds, so it seems safe to erase the two transposes on the right. But in $`(⟨B⟩+⟨D⟩)+T(T(x))` the left fails first and the right is never used in the result. To reuse an equation obtained for a small expression in places like this we need a justification. The four rules of §3.2 and the proof of §3.3 provide it.

Finally, consider a transformation that changes nothing. It returns the original expression, so it passes every comparison above. Yet nobody would say that it erased the double transposes. Then what condition should "erased" demand? This chapter splits the demand in two. Theorem 3.6 says that a transformation does not change the result, and Theorem 3.8 says that no two consecutive transposes remain anywhere in the output. The identity transformation satisfies only the first.

# What "the same result" means
%%%
tag := "ch03-s1"
%%%

The introduction gave us two demands. If a value comes out it must be the same value, and if an error comes out it must be the same error. Read $`u≈v` as "whatever input we supply, the two expressions return the same matrix or stop with the same first error". The definition writes this sentence as a formula. Defining sameness of meaning by comparing the results on every input follows the definition introduced in the further reading of Chapter 1 of the companion textbook _Programming Languages_ (PL).

*Definition 3.1 (Semantic equivalence).* For two expressions $`u` and $`v`, $`u≈v` means that $`\mathrm{eval}\ ρ\ u=\mathrm{eval}\ ρ\ v` in every environment $`ρ`. If the result is a matrix, both axes and all entries agree; if it is an error, the cause of the error and the order of the two shapes agree as well.

Compare two expressions by hand. The expressions $`x+⟨B⟩` and $`⟨B⟩+x` differ only in the order of the operands, so they look the same. In $`ρ_A` the first gives $`A[i,j]+1` at every coordinate $`(i,j)` and the second gives $`1+A[i,j]`; integer addition is commutative, so both are $`S`. In $`ρ_D` the first fails with $`\mathrm{mismatch}(3×1,\,2×3)` and the second with $`\mathrm{mismatch}(2×3,\,3×1)`. Both fail because the shapes do not match, but Definition 3.1 demands that even the order of the two shapes agree, so the two errors differ. Hence $`x+⟨B⟩≈⟨B⟩+x` is false. The single environment $`ρ_D` proves that it is false.

This definition may feel too strict. One could define a weaker relation that compares values only on inputs where both succeed. Defined as "the values agree in every environment where both expressions succeed", it would make the two expressions above equal. But under this weaker relation an expression that fails in every environment, such as $`⟨B⟩+⟨D⟩`, is equal to every expression: no environment succeeds, so there is no value to compare. The relation would even allow an optimization that turns a program that should fail into one that computes successfully. The question this book asked at the start demands the same value on success and the same first error on failure. It is natural to choose a relation exactly as strong as that demand. The four statements of §3.7 show what this strictness leads to.

We should state one simplification. The environments of this book give a matrix to every name, so there is no "undefined variable" failure, and evaluation errors arise only from the shape check of an addition. A real language also has an error for a name it cannot find. Adding one more kind of error would not change the arguments of this chapter, though, because Definition 3.1 asks only that the whole error value agree, whatever the error is.

In Lean, Definition 3.1 is one line, and we connect it to `HasEquiv` from the core library. The symbol `≈` is notation that the Lean core already provides through the `HasEquiv` class. Defining a new infix operator of our own would clash with the core notation and cause an ambiguity error, so we connect them with an `instance`. Both sides of the equation have type `Except EvalError Matrix`. A matrix is a structure, so two matrix values are equal when both axes and the entry functions are equal.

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
tag := "ch03-s2"
%%%

Let us now write "erase two transposes" as rules. Writing rules and turning them into an inductive predicate follows Chapter 9 of _The Hitchhiker’s Guide to Logical Verification_ (2026 edition; from now on, the _Hitchhiker’s Guide_). That book introduces rule induction in Section 6.3 and uses it for semantics in Chapter 9. Read the judgment $`u⟶v` as "erasing one double transpose at one place in the expression $`u` gives $`v`". One axiom does the erasing, and three rules that apply the axiom inside an expression do the rest.

*Definition 3.2 (Pair-erasure rules).* The judgment $`u⟶v` is defined by the following four rules.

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

Let us also see what happens when a rule is written wrongly. Suppose Pair were written as $`T(d)⟶d`. This rule erases every transpose; it is the same defect that §3.6 calls `badDrop`. In $`ρ_A` with $`d=x`, the left side $`T(x)` has the 3×2 value $`τ(A)` and the right side $`x` has the 2×3 value $`A`. The shapes already differ, so the two expressions are not equivalent. This means that the soundness theorem we prove later breaks in the Pair case. One wrongly written rule breaks the whole theorem, so it is worth reading the rules aloud before proving anything. Section 9.4 of the _Hitchhiker’s Guide_ gives a similar warning: one wrong variable name in a substitution rule creates a nondeterminism that can replace an arbitrary variable.

# Why the rules do not change the result
%%%
tag := "ch03-s3"
%%%

Now erase two transposes in the middle of an expression. If that part computes the same result, does the addition containing it compute the same result as well? The proof splits this question in two and answers the parts in turn. The first question is about the erased place itself: if we transpose an expression $`d` twice, is the result of $`d` unchanged? Lemma 3.3 answers it. The second question is about the expression around that place: if a subexpression has the same result, does the expression containing it have the same result? The congruence facts answer it. Theorem 3.4 follows the derivation tree of $`u⟶v`, using the first answer for Pair at the bottom and the second answer for each layer of InT, InL and InR stacked above it.

*Lemma 3.3 (One pair of transposes).* For every expression $`d`, $`T(T(d))≈d`.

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

*Theorem 3.4 (Soundness of the rules).* If $`u⟶v` then $`u≈v`.

_Proof._ By rule induction on the derivation of $`u⟶v`. A derivation is a finite tree built from the four rules, so for each rule we may assume that the property holds for the conclusions of its premises (the induction hypotheses) and must show that it holds for the conclusion of the rule. This is the method that Chapter 2 used to prove the forward direction of Theorem 2.2.

_Case Pair._ The conclusion is $`T(T(d))⟶d`, and Lemma 3.3 gives $`T(T(d))≈d`.

_Case InT._ The induction hypothesis for the premise $`u⟶v` is $`u≈v`. Congruence fact (ⓐ) gives $`T(u)≈T(v)`.

_Case InL._ Applying (ⓑ) to the induction hypothesis $`u≈v` gives $`u+r≈v+r`.

_Case InR._ Applying (ⓒ) to the induction hypothesis $`u≈v` gives $`l+u≈l+v`. This case answers the question posed in the introduction: may we rewrite the right operand of an addition whose left operand fails first? If the left operand $`l` fails, both expressions end with that error; if it succeeds, the same left value is followed by right results that the induction hypothesis makes equal. □

Two corollaries follow from Theorem 3.4. First, $`≈` is defined by an equation, so it is reflexive, symmetric and transitive. Therefore if we use the rules several times to get $`u⟶^{*}v`, every step preserves the result and $`u≈v`. Here $`u⟶^{*}v` is a sequence of zero or more uses of the rules. With zero uses, $`u` and $`v` are the same expression and $`u≈u` is reflexivity. Second, we obtain the same conclusion from the context view. If $`u≈v`, then $`C[u]≈C[v]` for every context $`C`. The proof is induction on the structure of $`C`: if $`C=□` this is the assumption itself, and if $`C=T(C')`, $`C=C'+r` or $`C=l+C'`, we apply (ⓐ), (ⓑ) or (ⓒ), respectively, to the induction hypothesis. Applying this fact to Lemma 3.3 gives $`C[T(T(d))]≈C[d]` for every context $`C` and expression $`d`. Read through the context view, this is another way to state Theorem 3.4.

# Rules and equivalence in Lean
%%%
tag := "ch03-s4"
%%%

In Lean the four rules correspond one to one to the constructors `pair`, `inT`, `inL` and `inR` of the inductive predicate `Rewrites`. This is the same form in which Chapter 2 wrote the evaluation judgment as an inductive predicate. A premise of a rule becomes an argument of the constructor, and the conclusion of the rule becomes the type that the constructor builds. Since `u` and `v` are determined by the type of the premise, we hide them in braces; the `r` of `inL` and the `l` of `inR` are expressions that do not occur in the premise, so they are explicit arguments.

```lean (name := Rewrites)
inductive Rewrites : Expr → Expr → Prop where
  | pair (d : Expr) : Rewrites (.trans (.trans d)) d
  | inT {u v : Expr} : Rewrites u v → Rewrites (.trans u) (.trans v)
  | inL {u v : Expr} (r : Expr) : Rewrites u v → Rewrites (.add u r) (.add v r)
  | inR (l : Expr) {u v : Expr} : Rewrites u v → Rewrites (.add l u) (.add l v)
```

Let us note why we write this predicate as a relation and not as a function. Chapter 2 wrote evaluation as rules in addition to a function in order to expose the _order and the premises_ of evaluation. The left-error rule does not demand a premise about the right operand, and the right-error rule demands the premise that the left succeeded. The rules of this chapter are a relation for a different reason. The rules do not fix the position to erase, so several steps are possible from one expression, and to prove once and for all, independently of the choice, that the meaning is preserved whichever position we pick, we need a relation, not a function. §3.5 defines a function that fixes the positions separately. A derivation written by hand is a term built by applying constructors, and Lean fills in the underscores from the form of the conclusion.

```lean (name := derivations)
example : Rewrites bigE sumExpr := .pair _

example : Rewrites (.add (.lit B) (.trans (.trans (.var "x")))) swapExpr :=
  .inR _ (.pair _)

example : Rewrites (.trans (.trans (.trans (.var "x")))) (.trans (.var "x")) := .pair _

example : Rewrites (.trans (.trans (.trans (.var "x")))) (.trans (.var "x")) :=
  .inT (.pair _)
```

The `.inR _ (.pair _)` of the second example is the second derivation of the previous section. The outer `.inR` takes the left expression as its argument (the underscore), and the inner `.pair` takes the expression to erase, $`d=x`, as its argument (the underscore). The last two examples are two different terms (`.pair _` and `.inT (.pair _)`) that prove the same judgment $`T(T(T(x)))⟶T(x)`, and both pass type checking. That is what it means to have two positions to erase.

Now let us move Theorem 3.4 into Lean. Lemma 3.3 comes first. The equation to obtain is `eval ρ (T (T d)) = eval ρ d`. A table after the code shows which line of the prose proof each Lean line corresponds to.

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
  * Prose proof of §3.3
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

In the proof of Theorem 3.4, the four branches that `induction h with` creates are the four cases of §3.3. Each branch is named after a constructor, and the induction hypothesis is received as `ih`. Each branch is one line that uses one of the facts above.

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

This completes the Lean counterpart of Theorem 3.4. From here on we leave the main line of the proof for a while and look in turn at tools for working with the rules: contexts and their equivalence, sequences of zero or more rule uses, expressions whose results diverge, inversion, wrongly written rules, and the dot notation that often trips up Lean proofs. The fragment below writes a context with one hole as an inductive type and defines $`C[u]` as `plug C u`.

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

The next theorem is the "context view" fact of §3.2. Its proof moves the prose proof given there line by line, so repeating it in the main text would only add length; we put it in the fold below. The first direction is induction on the derivation of `Rewrites` and wraps the context in one more layer for each rule. The second direction is induction on the context and uses one constructor for each layer.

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

The last example reads the second derivation of §3.2 through a context. It is $`C=⟨B⟩+□`, $`d=x`.

```lean
example : ∃ (C : Ctx) (d : Expr),
    Expr.add (.lit B) (.trans (.trans (.var "x"))) = plug C (.trans (.trans d)) ∧
    swapExpr = plug C d := ⟨.addR (.lit B) .hole, .var "x", rfl, rfl⟩
```
:::

The corollary in the context version and the soundness of sequences of zero or more rule uses have the same form as Theorem 3.4. `congr_ctx` is induction on the context. `Steps` is an inductive predicate with a reflexive branch and a branch in which "a sequence follows one rule step", and `Steps.sound` combines Theorem 3.4 with transitivity by induction on the length of the sequence. The homework problems [C03-REACH](chapter-03/index.html#C03-REACH) and [C03-WRAP](chapter-03/index.html#C03-WRAP) use `Steps`.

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

Let us check in Lean the expression $`T(T(x))+T(T(y))`, whose results diverged in §3.2. The statement `two_results_differ`, that the one-step results are different expressions, is proved by `intro h; cases h`. The left operands of the two additions are `.var` and `.trans`, different constructors, so a case analysis of the equation leaves no case. The last two examples are `Steps` terms in which both paths reach $`x+y` after two steps. For this expression the two diverging paths meet again, but that is not a theorem about rewriting systems in general (§3.8).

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

One more lemma is useful when designing rules: no rule applies to a leaf. The left sides of the rules have only the forms `.trans (.trans d)`, `.trans u`, `.add u r` and `.add l u`, and none of them matches a variable, so a case analysis of `h : Rewrites (.var x) v` leaves no case at all. `nomatch h` writes this in one line. It plays the same role as the inversion rules of Section 9.4 of the _Hitchhiker’s Guide_. Inversion is a tool for reading backwards in which forms a judgment can hold, and we use it to prove "this expression cannot be rewritten any further". Exercise [C03-CONTEXT](chapter-03/index.html#C03-CONTEXT) (Reading through contexts) uses this method on $`T(x)+T(y)`.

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

Lean also catches a wrongly written rule. `BadRewrites` below is the slip seen in §3.2: the judgment with $`T(d)⟶d` in place of Pair. Assume the statement that this judgment is sound, "`u ≈ v` for every `BadRewrites u v`", and apply it to the single rule with $`d=x`; we get the equivalence of `x` and `T(x)`. Observing the two expressions in $`ρ_A` gives the different shapes 2×3 and 3×2, and `decide` derives a contradiction. The slip is caught exactly where the Pair case of Theorem 3.4 needs Lemma 3.3.

```lean (name := badPair)
inductive BadRewrites : Expr → Expr → Prop where
  | pair (d : Expr) : BadRewrites (.trans d) d

theorem BadRewrites.not_sound : ¬ ∀ {u v : Expr}, BadRewrites u v → u ≈ v := by
  intro h
  exact not_equiv_of_observe (ρ := ρA) (by decide) (h (BadRewrites.pair (.var "x")))
```

Finally, writing Lean proofs, one often trips over the dot notation. If both sides of `≈` are expressions that start with a dot, such as `.trans (.trans d)` or `.var x`, Lean cannot determine the type of the two sides. The actual error is “Invalid dotted identifier notation: The expected type of `.trans` could not be determined”. Writing `Expr.` on one side to announce the type solves it. That is why `congr_trans` and `trans_trans` above start with `Expr.trans …`. On the other hand, `≈` is `HasEquiv.Equiv` and `Equiv` is defined as `∀ ρ, …`, yet `intro ρ` works immediately: this tactic unfolds the goal through the definitions and introduces an environment.

# Erasing everything in one traversal
%%%
tag := "ch03-s5"
%%%

The rules do not say which pair to erase. To put them into a compiler we need a function that takes an input expression and returns one expression. The simplest design traverses the expression once from the bottom up and, at every transpose it meets, decides by looking at the already folded child. The function $`\mathrm{walk}\ f` performs the traversal itself, and its argument $`f` decides what to do with one layer of transpose.

*Definition 3.5 (Traversal and optimization).* $`\mathrm{walk}\ f` leaves literals and variables as they are, folds the two children of an addition each in place, and at a transpose $`T(c)` first folds the child $`c` and then applies $`f` to the result. $`\mathrm{cancelPair}(c)` returns $`d` if $`c=T(d)`, and $`T(c)` otherwise. The optimizer is $`\mathrm{opt}=\mathrm{walk}\ \mathrm{cancelPair}`.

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

Lean checks the four rows of the table with `rfl`, because unfolding the definitions on both sides computes the same expression. This chapter goes further and lifts such computed examples to the universal Theorem 3.8.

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

$`\mathrm{opt}` is a function, not a rule, but its results agree with the rules. $`T(T(T(x)))` gives $`T(x)` whichever position is erased, and the function also returns $`T(x)`. What this chapter proves, however, is not "the function's result is the rules' result" but "the function does not change the meaning". That $`\mathrm{opt}(e)` can be reached from $`e` by finitely many rule uses is a separate property, treated in the homework problem [C03-REACH](chapter-03/index.html#C03-REACH). The property that Theorem 3.6 proves is $`P(e):\ \mathrm{walk}\ f\ e≈e`, by induction on the structure of the expression. Let us first make the induction principle explicit. Expressions are finite trees, so the following holds.

*Structural induction on expressions.* If a property $`P` holds (i) for every literal $`⟨m⟩` and (ii) for every variable $`x`, (iii) $`P(c)` implies $`P(T(c))`, and (iv) $`P(l)` and $`P(r)` imply $`P(l+r)`, then $`P(e)` holds for every expression $`e`.

Here is why. If some expression had $`P(e)` false, there would be a smallest such expression. If it is a leaf, (i) or (ii) rules it out; if it is a transpose or an addition, its children are smaller and satisfy $`P`, so (iii) or (iv) rules it out. Either way we have a contradiction. The premises $`P(c)`, $`P(l)` and $`P(r)` of (iii) and (iv) are the *induction hypotheses*. In this induction on expressions, those two items are the only places where induction hypotheses arise. In the rule induction of §3.3 and §3.4 the derivation tree is the object of the induction and the premises of the rules are the induction hypotheses. Here we split into cases by the form of the expression itself.

The condition to demand of the $`f` we pass to $`\mathrm{walk}` is a local law. When $`\mathrm{walk}` applies $`f`, the child is already folded, so we cannot know its form. So $`f` must correctly stand in for $`T(c)` for _every_ child $`c`. We first check this condition for $`\mathrm{cancelPair}`. If $`c=T(d)`, then $`\mathrm{cancelPair}(c)=d`, and Lemma 3.3 with symmetry gives $`d≈T(T(d))=T(c)`. If $`c` is anything else, then $`\mathrm{cancelPair}(c)=T(c)`, and reflexivity suffices.

*Theorem 3.6 (Preservation by a local rule).* If a function $`f:\mathrm{Expr}→\mathrm{Expr}` satisfies $`f(c)≈T(c)` for every child $`c`, then $`\mathrm{walk}\ f\ e≈e` for every expression $`e`. In particular $`\mathrm{opt}(e)≈e`.

_Proof._ We prove $`P(e):\ \mathrm{walk}\ f\ e≈e` by structural induction on $`e`.

_Case leaf ($`e=⟨m⟩` or $`e=x`)._ $`\mathrm{walk}` returns a leaf unchanged, so $`\mathrm{walk}\ f\ e=e` and reflexivity applies.

_Case $`e=T(c)`._ The induction hypothesis is $`\mathrm{walk}\ f\ c≈c`. By definition $`\mathrm{walk}\ f\ (T(c))=f(\mathrm{walk}\ f\ c)`. We connect this expression to $`T(c)` in two steps. The first step is the local law: putting $`\mathrm{walk}\ f\ c` in the place of the child gives $`f(\mathrm{walk}\ f\ c)≈T(\mathrm{walk}\ f\ c)`. The second step moves the induction hypothesis inside the transpose (congruence fact ⓐ): $`T(\mathrm{walk}\ f\ c)≈T(c)`. Joining the two steps by transitivity gives the following chain.

$$`\begin{gathered}\mathrm{walk}\ f\ (T(c))\;=\;f(\mathrm{walk}\ f\ c)\;≈\;T(\mathrm{walk}\ f\ c)\;≈\;T(c)\end{gathered}`

The second step is the same congruence argument as the InT case of Theorem 3.4.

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

The second is that Definition 3.1 contains `∀ ρ`. If we use a theorem proved for a fixed environment, like `walk_value`, directly for `opt e ≈ e`, Lean reports a “Type mismatch”, because the goal has the form `∀ ρ, …`. The second line of the error message shows the environment as unknown, as in `eval ?m.3 (walk cancelPair e) = eval ?m.3 e`. The fix is to introduce an environment with `fun ρ => …` first. `walk_equiv` in the next fragment is this wrapper. The local-law assumption reads as `∀ c, f c ≈ .trans c`, and `law c ρ` is equal by definition to the equation that `walk_value` demands, because `eval ρ (.trans c)` is the same as `(eval ρ c).map transpose`. `cancelPair_equiv` is the check we made earlier. The second clause of `cancelPair` takes every child that is not a transpose, so we must split into the four constructors with `cases c` before `cancelPair c` computes in each case.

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
Lean 4 formalization · `Chapter03.opt_equiv`

The companion module `ToyJaxBook.Core.Ch03` proves semantic preservation of the optimizer in `opt_equiv`. [View full proof](lean/Ch03.html#opt_equiv).
:::

All this is one structure: a local law for one node, lifted by a traversal to the whole tree, and then to the optimizer. The same structure is used again in Chapter 5: the theorem that translating and running an optimized expression keeps the result of the original expression uses `opt_equiv`.

# Are the pairs really gone?
%%%
tag := "ch03-s6"
%%%

Theorem 3.6 says that $`\mathrm{opt}` does not change the result, but it does not say that the double transposes are gone, because a transformation that does nothing satisfies the same conclusion. $`\mathrm{unchanged}(e)=e` gives the same result in every $`ρ`, so it satisfies the conclusion of Theorem 3.6. There is also $`\mathrm{walk}\ T`, which only rebuilds the expression. This traversal puts the $`T` back at every transpose, so it satisfies the local law $`T(c)≈T(c)`, and Theorem 3.6 guarantees $`\mathrm{walk}\ T\ e≈e`. Both transformations return their input unchanged. Theorem 3.6 alone cannot tell $`\mathrm{opt}` apart from them. The claim that the double transposes are gone is a property different from preservation, so it needs a different definition and a different proof.

The property we need is "nowhere in the output is there a transpose directly below a transpose". This is a condition on _every_ subtree of the expression. Looking only at the root, $`⟨B⟩+T(T(x))` is an addition and passes the condition, yet its right child contains a pair. So the definition recurses along the structure of the expression.

*Definition 3.7 (NoPair).* $`\mathrm{NoPair}(e)` is the proposition defined by the following recursion. It is true for literals and variables. For $`l+r` it is $`\mathrm{NoPair}(l)∧\mathrm{NoPair}(r)`. For $`T(c)` it says that $`c` does not start with a transpose and $`\mathrm{NoPair}(c)`.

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

*Theorem 3.8 (Structure of the output tree).* For every expression $`e`, $`\mathrm{NoPair}(\mathrm{opt}(e))`.

_Proof._ First we show an auxiliary fact: if $`\mathrm{NoPair}(c)` then $`\mathrm{NoPair}(\mathrm{cancelPair}(c))`. If $`c=T(d)`, then $`\mathrm{cancelPair}(c)=d`, and the second component of $`\mathrm{NoPair}(T(d))` is $`\mathrm{NoPair}(d)`. If $`c` is not a transpose, then $`\mathrm{cancelPair}(c)=T(c)`. Here $`c` does not start with a transpose and the assumption gives $`\mathrm{NoPair}(c)`, so $`\mathrm{NoPair}(T(c))`.

Now comes structural induction on $`e`. _Case leaf._ True. _Case $`e=T(c)`._ $`\mathrm{opt}(T(c))=\mathrm{cancelPair}(\mathrm{opt}(c))`. The induction hypothesis gives $`\mathrm{NoPair}(\mathrm{opt}(c))`, and the auxiliary fact shows that wrapping $`\mathrm{cancelPair}` around it keeps $`\mathrm{NoPair}`. _Case $`e=l+r`._ Pairing the two induction hypotheses gives $`\mathrm{NoPair}(\mathrm{opt}(l)+\mathrm{opt}(r))`. □

The first case of the auxiliary fact does the most work in this proof. If the folded child $`c'=\mathrm{opt}(c)` is $`T(d)`, then $`T(c')=T(T(d))` is a pair, so $`\mathrm{cancelPair}` erases that pair and leaves $`d`. The induction hypothesis says that $`c'` is already $`\mathrm{NoPair}`, so $`d` contains no pair either. In the other cases, adding $`T(c')` creates no new pair. This proof uses only the two cases of $`\mathrm{cancelPair}`, so preservation of meaning does not follow from this auxiliary fact alone. Theorem 3.6 proves preservation of meaning separately.

Check it on a concrete expression. $`\mathrm{opt}(⟨B⟩+T(T(T(x))))` folds both children of the addition and gives $`⟨B⟩+T(x)`. That the right child becomes $`T(x)` we saw in the table above. By definition, $`\mathrm{NoPair}(⟨B⟩+T(x))` is the conjunction of $`\mathrm{NoPair}(⟨B⟩)` and $`\mathrm{NoPair}(T(x))`. The first is true because it is a literal. The second is the conjunction of "$`x` does not start with a transpose" (true, it is a variable) and $`\mathrm{NoPair}(x)` (true). The original expression $`⟨B⟩+T(T(T(x)))`, on the other hand, is not $`\mathrm{NoPair}`: in the right child, the first component of $`\mathrm{NoPair}(T(T(T(x))))`, "$`T(T(x))` does not start with a transpose", is false. Theorem 3.8 makes this check for every expression at once.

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
  * Theorem 3.6 (preservation of meaning)
  * Theorem 3.8 (NoPair)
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

The transformation in the first row keeps the meaning but has no structure. For $`e=T(T(x))`, $`\mathrm{unchanged}(e)=e`, and $`\mathrm{notTrans}(T(x))`, the first component of $`\mathrm{NoPair}(e)`, is false. The $`\mathrm{walk}\ \mathrm{badDrop}` of the second row has the structure but loses the meaning. This transformation erases every transpose, so its output contains no transpose at all, and $`\mathrm{NoPair}(\mathrm{walk}\ \mathrm{badDrop}\ e)` holds for every expression. Viewed as a local function too, $`\mathrm{NoPair}(c)` trivially implies $`\mathrm{NoPair}(\mathrm{badDrop}(c))`. Instead, it violates the _assumption_ of Theorem 3.6. With $`c=x` and $`ρ=ρ_A`, the value of $`\mathrm{badDrop}(x)` is $`A`, which is 2×3, and the value of $`T(x)` is $`τ(A)`, which is 3×2. The shapes differ, so $`\mathrm{badDrop}(c)≈T(c)` does not hold for every $`c`. With a function that violates the assumption, the conclusion breaks too: for $`e=T(x)`, $`\mathrm{walk}\ \mathrm{badDrop}\ e=x` is not equivalent to $`T(x)`. The two defects violate different theorems, so they need different proofs.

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

`badDrop_normal` is an induction of the same form as Theorem 3.8, but in the transpose branch `badDrop` returns its argument unchanged, so the induction hypothesis is already the conclusion. The proof `fun h => h.1` of `unchanged_not_normal` uses directly that the first component of the assumption `h : NoPair (T (T x))` is `notTrans (T x)`, that is, `False`. The `not_equiv_of_observe` in `badDrop_breaks_law` is the tool of §3.1.

One more point is worth knowing. A defect that erases a single transpose goes unnoticed if the input is badly chosen. For the symmetric square matrix $`[[0,1],[1,2]]`, $`\mathrm{badDrop}(x)` and $`T(x)` are the same matrix. For the asymmetric square matrix $`[[0,1],[2,3]]`, $`T(x)=[[0,2],[1,3]]`, so the entries differ. For $`A`, which is 2×3, the shapes already differ. Finding a counterexample means knowing in which property a defect shows. Exercise [C03-SYMMETRY](chapter-03/index.html#C03-SYMMETRY) tests this directly on three concrete inputs.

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

Finally, we state one practical lemma: if $`\mathrm{NoPair}(e)` then $`\mathrm{opt}(e)=e`. That is, $`\mathrm{opt}` leaves an expression that has no pair untouched. The proof is a structural induction like that of Theorem 3.8; this chapter does not write it out and leaves it to the homework problem [C03-IDEMPOTENT](chapter-03/index.html#C03-IDEMPOTENT). Combining this lemma with Theorem 3.8 gives the idempotence of $`\mathrm{opt}`: $`\mathrm{opt}(e)` is $`\mathrm{NoPair}`, so $`\mathrm{opt}(\mathrm{opt}(e))=\mathrm{opt}(e)`.

# Strange but interesting equivalences
%%%
tag := "ch03-s7"
%%%

To show how a definition behaves at the extremes, Section 10.1 of the _Hitchhiker’s Guide_ lists four "bizarre but interesting" Hoare triples. Let us test Definition 3.1 in the same way. Before reading on, predict on paper whether each of the four statements below is true or false, and write down your reason in one line each.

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

*2 is false.* §3.1 has already shown this. In an environment where the value of $`x` is 2×3 the two expressions give the same sum, but in $`ρ_D` the pair of shapes in the error is swapped. Having the same value and having the same result are different facts.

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

In conclusion: on inputs where they succeed the two expressions give the same value, but among the inputs where they fail there are environments where the errors differ, and one such environment is enough to make the equivalence false. The plausible "distribute the transpose" optimization is not justified under Definition 3.1, because the definition promises even the shapes in which an error is reported, not only equal values.

*4 is false.* With 0 rows a matrix has no entries, but its number of columns is part of the value. If we print only `toRows`, both matrices show as an empty list and read like the same value. But Definition 3.1 compares both axes and the whole entry function, and the two shapes differ (3 columns against 0). A context tells them apart as well. $`⟨Z_{0×3}⟩+⟨Z_{0×3}⟩` succeeds with a $`0×3` matrix because both axes agree, but $`⟨Z_{0×3}⟩+⟨Z_{0×0}⟩` fails with $`\mathrm{mismatch}(0×3,\,0×0)` because the numbers of columns differ: $`3≠0`. Even when the value is empty, the shape decides whether an addition succeeds.

```lean (name := zeroRows)
def Z03 : Matrix := ⟨0, 3, fun i _ => i.elim0⟩
def Z00 : Matrix := ⟨0, 0, fun i _ => i.elim0⟩

theorem not_equiv_zero : ¬ Expr.lit Z03 ≈ Expr.lit Z00 :=
  not_equiv_of_observe (ρ := ρA) (by decide)
```

```lean -show
example : Chapter03.swapExpr = Chapter02.swapExpr := rfl
example : Chapter03.Z03 = Chapter02.Z03 := rfl
example : Chapter03.Z00 = Chapter02.Z00 := rfl

#guard toRows Z03 == toRows Z00
#guard observe ρA (.add (.lit Z03) (.lit Z03)) == .ok ((0, 3), [])
#guard observe ρA (.add (.lit Z03) (.lit Z00)) == .error (.shapeMismatch (0, 3) (0, 0))
```

The lesson of the four statements is that Definition 3.1 is not a relation that compares only values. It also compares whether there is an error, the order of the shapes that the error names, and the shape of an empty matrix. This strictness is exactly as strong as "the same down to the first error", which the question at the start of the book demands.

# Limits and the next chapter
%%%
tag := "ch03-s8"
%%%

$`≈` looks only at the final result. It says nothing about how many additions the computation performed, which matrices it built along the way, or where in memory the values were placed. So the conclusion of this chapter is not "$`\mathrm{opt}(e)` is faster". We may expect that removing double transposes usually reduces the computation, but proving that claim would need a separate cost model. The $`\mathrm{NoPair}` of Theorem 3.8 also guarantees only that no adjacent pair remains; it says nothing about the minimal number of transposes. For example, $`T(x)+T(y)` has two transposes, yet the rules of this chapter stop at it. The direct reason they stop is that there is no adjacent pair. Indeed, $`\mathrm{opt}(T(x)+T(y))` equals its input. Reducing it to $`T(x+y)`, with a single transpose, is a separate matter. The third statement of §3.7 shows that the two expressions are not equivalent, so a distribution rule cannot be added as a sound rule the way the pair-erasure rule was.

```lean
example : opt distLeft = distLeft := rfl
```

Let us also be clear about what this chapter does not cover. The first is confluence and termination of general rewriting systems. Already for $`T(T(x))+T(T(y))` the results after one step split into two. For this expression both paths reach $`x+y` after two steps, but that is a fact that happens to hold for this one rule. Confluence, the property that diverging paths always meet again, needs a proof in general, and Baader and Nipkow's _Term Rewriting and All That_ covers the methods. Termination of this rule is easy: Pair removes two nodes, so the number of rule uses cannot exceed the size of the expression. Proofs of the general theorems, however, are beyond the scope of this course. The second is generalizing contexts. The context $`C` of this chapter has only one hole. This book needs neither contexts with two holes nor contexts that also change the environment.

Finally, let us connect to the next chapter. Imagine that a machine reading one cell at a time runs the folded expression $`x+⟨B⟩`. To perform the addition at the root it needs the value of $`x` and $`B` at the same time. But the machine reads its instructions one line at a time, so after reading $`x` it must keep the value of $`x` somewhere while it reads $`B`. Chapter 4 makes that storage place the machine's stack and sets up the rules by which instructions read and write values on the stack. Theorem 3.6, which this chapter leaves behind, takes one step in the proof of Theorem 5.3 in Chapter 5: running the code of an optimized expression keeps the value and the first error of the source.

# Lean constructs introduced in this chapter
%%%
tag := "ch03-s9"
%%%

As in Section 6.8 of the _Hitchhiker’s Guide_, we list only names and one-line descriptions, grouped by kind. Constructs used in the two previous chapters are not explained again. These are the data type `inductive`, recursion by pattern matching, `abbrev` and `rw` of Chapter 1, and the inductive predicates, `induction … with`, `cases`, `cases h : … with`, `by_cases`, `simp only`, `exact`, `intro`, the logical symbols `∀`, `↔`, `∧` and `∃`, the projections `.1` and `.2`, the existential evidence `⟨R, h⟩`, and `▸` of Chapter 2.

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
  * declaration
  * recursive definition of a `Prop` value
  * Defines a proposition by pattern matching (`NoPair`, `notTrans`), using `True`, `False` and `∧`.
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

Some places use the tools of the earlier chapters more widely. The `∧` evidence and the projections of Chapter 2 serve in this chapter as evidence for recursive `Prop` definitions (`⟨True.intro, h⟩`, `h.1`, `h.2`). The existential evidence `⟨R, h⟩` of Chapter 2 grows, in `rewrites_trans_inv`, into `⟨w, h₁, h₂⟩`, which holds a witness and several pieces of evidence. The context with a hole, `Ctx`, and `plug` are definitions of this chapter, built with the data types and the recursion by pattern matching of Chapter 1.

This table contains only what the code in the main text uses for the first time. The two proofs folded in §3.4 use `constructor` (splits `↔` into two directions), `obtain` and `rintro` (unpack existential propositions and conjunctions, and substitute), and `rcases` (splits `∨` and unpacks `∃` in one go); the first paragraph of each fold describes their roles. These are the tools that _take apart_ existential and disjunctive propositions.

The last command checks which axioms the two central theorems of this chapter rely on. The three lines below correspond to Theorem 3.4, the corollary of Theorem 3.6, and Theorem 3.8.

```lean (name := axioms)
#print axioms Rewrites.sound
#print axioms opt_equiv
#print axioms opt_normal
```

```leanOutput axioms
'Chapter03.Rewrites.sound' depends on axioms: [propext, Quot.sound]
```

```leanOutput axioms
'Chapter03.opt_equiv' depends on axioms: [propext]
```

```leanOutput axioms
'Chapter03.opt_normal' depends on axioms: [propext]
```

The output reports that `Rewrites.sound` relies on `propext` and `Quot.sound`, and that `opt_equiv` and `opt_normal` rely only on `propext`. All of them are standard axioms of the Lean core (they come from propositional extensionality and function extensionality). If a `sorry` remained in a proof, `sorryAx` would appear in this list.

The practice problems of this chapter are in the [Exercises](chapter-03/index.html#ch03-exercises) and [Homework](chapter-03/index.html#ch03-homework) sections.

# Exercises
%%%
tag := "ch03-exercises"
number := false
%%%

These are hand calculations, counterexamples and short Lean proofs that use the definitions of the main text directly. Write on paper first, before you solve them in Lean. Copying a starter file and running the checker work as described at the head of the [Chapter 1 exercises](chapter-01/index.html#ch01-exercises).

## C03-APPLY · Applying the rules by hand
%%%
tag := "C03-APPLY"
%%%

Apply the rules and $`\mathrm{opt}` by hand to the fourfold transpose $`T(T(T(T(x))))` and to $`T(x)+T(⟨B⟩)`. First work out on paper the expression that $`\mathrm{opt}` returns, then check that Lean gives the same answer. The starter file defines the two expressions as `four` and `mixed`.

1. Which expression is `opt four`? Are both pairs gone? Write the answer in `ex1aAnswer` and prove `ex1a`.
1. Write a sequence of rule uses from `four` to $`x`. It uses the rules twice (`ex1b`).
1. `mixed` has no pair to erase. Check this with `NoPair` (`ex1c`) and show `opt mixed = mixed` (`ex1d`).

```
cp -n exercises/03/C03-APPLY.lean MyC03Apply.lean
python3 check_exercise.py C03-APPLY MyC03Apply.lean
```

[Solution](chapter-03/index.html#sol-C03-APPLY)

:::disclosure
Hint · Fold from the inside out

$`\mathrm{opt}` folds the children first. Starting from the innermost $`T(x)`, apply $`\mathrm{cancelPair}` once per layer and write the steps in a table.
:::

## C03-CONTEXT · Reading through contexts
%%%
tag := "C03-CONTEXT"
%%%

§3.2 reads a rule derivation as a pair of a context $`C` and an expression $`d`. Find these pairs yourself for two expressions other than the examples in the main text.

1. In $`T(⟨B⟩+T(T(x)))` the pair to erase is inside the right operand of the addition, and the whole addition sits under one layer of transpose. Choose the context `ctxN` and the expression `dN` (`ex2a`), and write the derivation term of the same judgment as well (`ex2a_rewrites`).
1. $`T(T(y))+T(T(T(x)))` has three positions where a rule applies. For each position write the pair of a context and an expression (`ctxL` and `dL`, `ctxR` and `dR`, `ctxI` and `dI`) (`ex2b`), and count how many different expressions result after one step. The two positions on the right give the same expression (`ex2b_same`), and the position on the left gives a different one (`ex2b_differ`).
1. $`T(x)+T(y)` cannot be rewritten in any way. Show this by inversion (`ex2c`).

```
cp -n exercises/03/C03-CONTEXT.lean MyC03Context.lean
python3 check_exercise.py C03-CONTEXT MyC03Context.lean
```

[Solution](chapter-03/index.html#sol-C03-CONTEXT)

:::disclosure
Hint 1 · From the root to the hole

A context is the path from the root down to the hole. In $`T(⟨B⟩+T(T(x)))` the path goes through one layer of transpose, then into the right of the addition, then to the hole.
:::

:::disclosure
Hint 2 · Inversion twice

Take the assumption with `intro h` (`v` is already an argument of the theorem). The first `cases h` rules out `pair`, because the root of the left side is an addition, and leaves only `inL` and `inR`. One more `cases` inside rules out `pair` again, because the child of $`T(x)` or $`T(y)` is a variable.
:::

## C03-PROBE · Inputs that expose a defect
%%%
tag := "C03-PROBE"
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
cp -n exercises/03/C03-PROBE.lean MyC03Probe.lean
python3 check_exercise.py C03-PROBE MyC03Probe.lean
```

[Solution](chapter-03/index.html#sol-C03-PROBE)

:::disclosure
Hint · What the two candidates compute

After `dupLeft` the expression is $`x+x`. When do $`A+y` and $`A+A` succeed with the same shape, and when does only one of them succeed?
:::

## C03-SYMMETRY · Symmetric and asymmetric
%%%
tag := "C03-SYMMETRY"
%%%

1. Choose a square matrix `blindM` for which `badDrop` applied to $`x` looks the same as $`T(x)`, and a square matrix `sharpM` for which they differ in the entries (`ex4a_blind`, `ex4a_sharp`).
1. Reproduce the third statement of §3.7 on other inputs. Choose `xs` and `ys` so that, with `xs` put in $`x` and `ys` put in $`y`, $`T(x)+T(y)` and $`T(x+y)` fail with different pairs of shapes (`ex4b`). The two shapes must not both be square. Find the reason in §3.7 and write it down.

```
cp -n exercises/03/C03-SYMMETRY.lean MyC03Symmetry.lean
python3 check_exercise.py C03-SYMMETRY MyC03Symmetry.lean
```

[Solution](chapter-03/index.html#sol-C03-SYMMETRY)

:::disclosure
Hint 1 · Symmetric about the diagonal

For a square matrix $`m` to satisfy $`τ(m)=m`, every coordinate must have $`m[i,j]=m[j,i]`. In `sharpM`, put different numbers at $`(0,1)` and $`(1,0)`.
:::

:::disclosure
Hint 2 · The row with different errors

Look at the row of the table in §3.7 where the two expressions give different errors. What shapes do the two inputs of that row have?
:::

# Homework
%%%
tag := "ch03-homework"
number := false
%%%

These problems extend the language and the rules. Copying a starter file and checking it work as in the exercises.

The homework problem [C03-SCALE](chapter-03/index.html#C03-SCALE) and the homework of Chapter 5 share a traversal over `SExpr`, the extended language of Chapter 2. `SExpr` adds the scalar multiple $`a·e` with an integer factor $`a`, and the three definitions below are $`\mathrm{walk}`, $`\mathrm{cancelPair}` and $`\mathrm{opt}` with one more branch for the scalar multiple. That branch folds only the child and keeps the factor.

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

## C03-LITERAL · Folding literals
%%%
tag := "C03-LITERAL"
%%%

Add the rule $`T(⟨m⟩)⟶⟨τ(m)⟩`. The new judgment `Rewrites₂` is the four rules of `Rewrites` plus `lit`.

1. Prove the new case of Theorem 3.4 (the `lit` branch of `Rewrites₂.sound`).
1. Reuse `walk_equiv` from the main text to obtain preservation for `walk foldLiteral`, the traversal that also folds literals. In the case split of `foldLiteral_equiv`, find the child for which the assumption `∀ c, f c ≈ T(c)` of `walk_equiv` first needs a new proof.
1. $`\mathrm{opt}` does nothing to $`T(⟨B⟩)`, but `walk foldLiteral` computes it. Write the result in `foldedB` (`foldedB_spec`).

```
cp -n exercises/03/C03-LITERAL.lean MyC03Literal.lean
python3 check_exercise.py C03-LITERAL MyC03Literal.lean
```

[Solution](chapter-03/index.html#sol-C03-LITERAL)

:::disclosure
Hint · Transposing a single literal

Unfold `eval ρ (.trans (.lit m))` and `eval ρ (.lit (transpose m))` separately. Both are the same `Except.ok` value.
:::

## C03-IDEMPOTENT · Fixed points and idempotence
%%%
tag := "C03-IDEMPOTENT"
%%%

Prove the practical lemma stated at the end of §3.6, and combine it with Theorem 3.8 to obtain idempotence.

1. If $`\mathrm{NoPair}(e)` then $`\mathrm{opt}(e)=e` (`opt_fixed`).
1. From this fact and Theorem 3.8, obtain $`\mathrm{opt}(\mathrm{opt}(e))=\mathrm{opt}(e)` (`opt_idem`).

```
cp -n exercises/03/C03-IDEMPOTENT.lean MyC03Idempotent.lean
python3 check_exercise.py C03-IDEMPOTENT MyC03Idempotent.lean
```

[Solution](chapter-03/index.html#sol-C03-IDEMPOTENT)

:::disclosure
Hint · The transpose branch

Unfold `opt` with `simp only [opt, walk] at *` and use the induction hypothesis; the goal becomes `cancelPair c = .trans c`. Since `h.1` says that $`c` does not start with a transpose, split with `cases c`.
:::

## C03-REACH · `opt e` is reachable by the rules
%%%
tag := "C03-REACH"
%%%

`Steps` is zero or more uses of `Rewrites`. The starter file gives three lemmas, `steps_append`, `steps_congrT` and `steps_congrAdd`. Use them to prove that $`\mathrm{opt}(e)` is obtained from $`e` by finitely many rule uses (`opt_steps`). This is an advanced problem.

```
cp -n exercises/03/C03-REACH.lean MyC03Reach.lean
python3 check_exercise.py C03-REACH MyC03Reach.lean
```

[Solution](chapter-03/index.html#sol-C03-REACH)

:::disclosure
Hint · The transpose branch in two stages

First move the induction hypothesis inside the transpose to get $`T(c)⟶^{*}T(\mathrm{opt}(c))`. Then split with `cases hc : opt c` into the case where $`\mathrm{cancelPair}` erases a pair and the case where it puts the $`T` back.
:::

## C03-WRAP · Two transposes around every variable
%%%
tag := "C03-WRAP"
%%%

`wrapVars` wraps every variable leaf in two transposes, turning it into $`T(T(x))`.

1. Show with `Steps` that the result comes back to the original expression (`wrap_steps`). The starter file gives `steps_trans_congr` and `steps_add_congr`, which state the same as two lemmas of [C03-REACH](chapter-03/index.html#C03-REACH).
1. The semantic equivalence `wrap_equiv` follows from that result. Write in one sentence what happened, in the language of the rules.

```
cp -n exercises/03/C03-WRAP.lean MyC03Wrap.lean
python3 check_exercise.py C03-WRAP MyC03Wrap.lean
```

[Solution](chapter-03/index.html#sol-C03-WRAP)

:::disclosure
Hint · The variable branch

In the variable branch, the sequence `.step (.pair _) (.refl _)`, which uses Pair once, is enough. In the other branches, put the induction hypotheses into the given lemmas.
:::

## C03-SCALE · Scalar multiples
%%%
tag := "C03-SCALE"
%%%

This problem is for readers who continue the scalar strand. The scalar language `SExpr` and its evaluation `seval` are defined in Chapter 2, and the matrix operation `scaleMatrix` in Chapter 1. This problem uses the shared definitions `swalk` and `scancel` above.

1. Prove the new case of `swalk_value`.
1. Complete the `scale` clause of `SNoPair`. Consider whether the rule Pair applies when a `scale` sits between the $`T` of $`T(a·e)` and $`e`. Once you have decided the clause, prove the new case of `sopt_normal` and `scale_not_normal`.
1. In an environment where the shape of $`x` is 2×3, $`0·(x+⟨B⟩)` gives the 2×3 zero matrix `Z23`, so it has the same value as the constant `⟨Z23⟩` (check this by hand with $`A` and $`B`). For $`x=D`, however, they differ. Prove the latter (`zero_const_not_equiv`).

```
cp -n exercises/03/C03-SCALE.lean MyC03Scale.lean
python3 check_exercise.py C03-SCALE MyC03Scale.lean
```

[Solution](chapter-03/index.html#sol-C03-SCALE)

:::disclosure
Hint · One environment is enough

Apply the assumption `h` to `ρD`. The equation saying that the left expression gives an error is proved by `rfl`; rewriting with it leaves an assumption that equates an error with an `ok` value.
:::

# Solutions
%%%
tag := "ch03-solutions"
number := false
%%%

## C03-APPLY · Applying the rules by hand
%%%
tag := "sol-C03-APPLY"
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

## C03-CONTEXT · Reading through contexts
%%%
tag := "sol-C03-CONTEXT"
%%%

In $`T(⟨B⟩+T(T(x)))` the hole is inside the right of the addition, with one layer of $`T` above it: $`C=T(⟨B⟩+□)` and $`d=x`. The derivation term is `.inT (.inR _ (.pair _))`. Reading the context from the outside in (transpose, right of the addition, hole) mirrors stacking the rules from the inside out.

There are three positions. The left pair has $`C=□+T(T(T(x)))` and $`d=y`. In the three layers on the right, the outer pair has $`C=T(T(y))+□` and $`d=T(x)`, and the pair one layer further in has $`C=T(T(y))+T(□)` and $`d=x`. The last two give the same expression $`T(T(y))+T(x)` after one step, and the left pair gives a different expression, $`y+T(T(T(x)))`. So there are 2 different expressions after one step. Three positions but only two results: this is the distinction between "derivations" and "results" from §3.2.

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

## C03-PROBE · Inputs that expose a defect
%%%
tag := "sol-C03-PROBE"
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

## C03-SYMMETRY · Symmetric and asymmetric
%%%
tag := "sol-C03-SYMMETRY"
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

## C03-LITERAL · Folding literals
%%%
tag := "sol-C03-LITERAL"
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

## C03-IDEMPOTENT · Fixed points and idempotence
%%%
tag := "sol-C03-IDEMPOTENT"
%%%

On a `NoPair` expression, $`\mathrm{cancelPair}` only puts transposes back. The transpose branch shows that the child is not a transpose (`h.1`) and so leaves the $`T` in place, and the addition branch uses the two induction hypotheses. Hence $`\mathrm{opt}(e)` is `NoPair` by Theorem 3.8, and applying $`\mathrm{opt}` once more does not change it.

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

## C03-REACH · `opt e` is reachable by the rules
%%%
tag := "sol-C03-REACH"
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

## C03-WRAP · Two transposes around every variable
%%%
tag := "sol-C03-WRAP"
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

## C03-SCALE · Scalar multiples
%%%
tag := "sol-C03-SCALE"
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
end Chapter03
```
