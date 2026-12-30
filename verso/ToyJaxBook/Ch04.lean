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
*In this chapter.* Say when two expressions give the same result on every input, write the erasure of two adjacent transposes as rules, and prove that a rewrite keeps the value and the first error, also inside a larger expression.

*Prerequisites.* Chapters 2 and 3.

*Next.* Chapter 5 builds an optimizer that erases every such pair in one pass and proves that it keeps the result.
:::

*Lean 4* · [The Lean file of this chapter](lean/Ch04.html) · [All Lean sources](lean/index.html) · Module `Chapter04` · 3 exercises & homework (`C04-CONTEXT`–`C04-WRAP`)

:::keyTerms
Term :: Symbol / Lean :: Meaning :: First use
Semantic equivalence :: $`u ≈ v`, `Equiv` :: `∀ ρ, eval ρ u = eval ρ v`: identical matrix or identical first error in all environments :: §4.1
Rewrite :: $`u ⟶ v`, `Rewrites` :: One-step erasure of an adjacent pair $`T(T(d))` anywhere inside an expression :: §4.2, §4.4
Context :: $`C`, `Ctx`, `plug` :: Outer expression frame with a single hole $`□` where a subexpression sits :: §4.5
Congruence :: `congr_trans`, `congr_addL`, `congr_addR` :: Replacing a subexpression by an equivalent one preserves equivalence of the whole :: §4.3–4.4
:::

An optimizing compiler rewrites a program before it sees any input. A rewrite is allowed only if nobody who runs the program can notice it: the value must stay the same, and so must the error when the program fails.

*Which rewrites keep both the value and the first error?*

If the evaluator of Chapters 2 and 3 is an idealized interpreter, the rules of this chapter are an idealized optimizer. We define when two expressions are equivalent, write the erasure of one pair $`T(T(d))` at any place as four rules, and prove that every rewrite by these rules is sound.

:::figureDiagram "ch04-context-congruence"
Plugging `T(T(x))` versus `x` into context `C = ⟨B⟩ + □` preserves both successful sums in `ρ_A` and left-first shape mismatches in `ρ_D`.
:::

:::table +header
*
  * Aspect
  * Syntactic equality (`u = v`)
  * Semantic equivalence (`u ≈ v`)
*
  * Definition
  * Identical `Expr` constructor trees node for node
  * `∀ ρ, eval ρ u = eval ρ v` across every environment `ρ`
*
  * Double transpose
  * `Expr.trans (.trans d) ≠ d` (sizes differ by `2`)
  * `Expr.trans (.trans d) ≈ d` (`trans_trans`, Lemma 4.3)
*
  * Error sensitivity
  * Trivial because identical trees evaluate identically
  * Demands identical `EvalError` (including shape order `(p, q)`) whenever a run fails
*
  * Congruence in context `C`
  * Built into Lean's `=` (`rw` substitutes anywhere)
  * Must be proved per constructor (`congr_trans`, `congr_addL`, `congr_addR`)
:::

The chapter uses the following results.

:::table +header
*
  * Number
  * Statement
  * Lean name
*
  * Theorem 1.5
  * Transposing a matrix twice gives it back: $`τ(τ(m))=m`.
  * `transpose_twice`
*
  * Definition 2.4
  * An addition evaluates its left operand first and stops at the first error; a transpose passes an error on unchanged.
  * `eval`
*
  * Definition 3.1, Theorem 3.2
  * Definition 3.1 writes the rules as an inductive predicate. Theorem 3.2 says that $`ρ⊢e⇓R` implies $`\mathrm{eval}\ ρ\ e=R`, by rule induction on the derivation.
  * `Evaluates`, `Evaluates.toEval`
:::

```lean -show
namespace Chapter04

open Chapter01 (Matrix shape transpose transpose_twice sample column view toRows)
open Chapter01 (scaleMatrix)
open Chapter02 (Expr Env eval inputs observe Observation EvalError SExpr seval)
```

The examples are those of the earlier chapters. $`A=[[−2,−1,0],[1,2,3]]` and $`B` are 2×3, every entry of $`B` is 1, and $`D=[[2],[1],[0]]` is 3×1. The environment $`ρ_A` gives $`A` to $`x`, $`ρ_D` gives $`D` to $`x`, and both give $`D` to every other name. In $`ρ_A` the running example $`E=T(T(x+⟨B⟩))` gives $`\mathrm{ok}(S)` with $`S=A+B=[[−1,0,1],[2,3,4]]`. In $`ρ_D` it gives $`\mathrm{error}(\mathrm{mismatch}(3×1,\,2×3))`.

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

The proofs rewrite with four equations of `eval`, one for each kind of expression. Each is `rfl`, because unfolding the definition turns both sides into the same term.

```lean (name := eval_eqs)
theorem eval_lit (ρ : Env) (m : Matrix) : eval ρ (.lit m) = .ok m := rfl

theorem eval_var (ρ : Env) (x : String) : eval ρ (.var x) = .ok (ρ x) := rfl

theorem eval_trans (ρ : Env) (e : Expr) :
    eval ρ (.trans e) = (eval ρ e).map transpose := rfl

theorem eval_add (ρ : Env) (l r : Expr) :
    eval ρ (.add l r) =
      (eval ρ l).bind fun a => (eval ρ r).bind fun b => Chapter02.addMatrices a b := rfl
```

In `eval_trans`, `.map transpose` applies `transpose` to a successful value and passes an error on unchanged.

# What "the same result" means
%%%
tag := "same-result"
%%%

Erase the two outer transposes of $`E`. In $`ρ_A` the expression $`x+⟨B⟩` gives $`S`, as $`E` does. In $`ρ_D` its addition fails with $`\mathrm{mismatch}(3×1,\,2×3)`, and $`E` passes the same error through both transposes. Two environments are not a proof for all environments, and the second one shows what “the same” has to cover: an error must agree too.

*Definition 4.1 (Semantic equivalence).* Two expressions $`u` and $`v` are *semantically equivalent*, written $`u≈v`, when $`\mathrm{eval}\ ρ\ u=\mathrm{eval}\ ρ\ v` in every environment $`ρ`. For a matrix result this means both axes and all entries; for an error, the cause and the order of the two shapes.

The order of the shapes matters at once. The expressions $`x+⟨B⟩` and $`⟨B⟩+x` both give $`S` in $`ρ_A`, because integer addition is commutative. In $`ρ_D` the first fails with $`\mathrm{mismatch}(3×1,\,2×3)` and the second with $`\mathrm{mismatch}(2×3,\,3×1)`. So $`x+⟨B⟩≈⟨B⟩+x` is false, and the single environment $`ρ_D` refutes it.

A weaker relation that compares values only where both expressions succeed would make these two equal. But under it an expression that fails in every environment, such as $`⟨B⟩+⟨D⟩`, would equal every expression, and an optimizer could turn a failing program into one that computes a value. Definition 4.1 asks for exactly what the question asks: the same value on success and the same first error on failure.

In Lean the definition is one line. The symbol `≈` already belongs to the core class `HasEquiv`, so we give an `instance` instead of a new infix operator, which would clash with the core notation. Both sides of the equation have type `Except EvalError Matrix`.

```lean (name := Equiv)
def Equiv (u v : Expr) : Prop := ∀ ρ, eval ρ u = eval ρ v

instance : HasEquiv Expr := ⟨Equiv⟩
```

To refute an equivalence, one environment is enough. The lemma below says: if the observations `observe ρ u` and `observe ρ v` (the shape and rows, or the error) differ in some $`ρ`, then $`u≈v` is false. Its proof is a function that takes an equivalence `heq` and turns `heq ρ` into equal observations, which contradicts `h`. `decide` then checks by computation that $`x+⟨B⟩` and $`⟨B⟩+x` differ in $`ρ_D`.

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

The relation $`≈` is reflexive, symmetric and transitive, because equality is, once for each $`ρ`. A proof of $`u≈v` is a function from environments to equations, so each property is a `fun` over $`ρ`.

```lean
theorem equiv_refl (e : Expr) : e ≈ e := fun _ => rfl

theorem equiv_symm {u v : Expr} (h : u ≈ v) : v ≈ u := fun ρ => (h ρ).symm

theorem equiv_trans {u v w : Expr} (h₁ : u ≈ v) (h₂ : v ≈ w) : u ≈ w :=
  fun ρ => (h₁ ρ).trans (h₂ ρ)
```

# A rule that erases one pair of transposes
%%%
tag := "pair-rule"
%%%

Now we write “erase two transposes” as rules. Read the judgment $`u⟶v` as “erasing one pair $`T(T(\cdot))` at one place in $`u` gives $`v`”. One axiom erases, and three rules carry it into an expression.

*Definition 4.2 (Pair-erasure rules).* The judgment $`u⟶v` is defined by four rules.

$$`\dfrac{}{\text{T(T(d)) ⟶ d}}\;\textsf{Pair}\qquad \dfrac{\text{u ⟶ v}}{\text{T(u) ⟶ T(v)}}\;\textsf{InT}\qquad \dfrac{\text{u ⟶ v}}{\text{u + r ⟶ v + r}}\;\textsf{InL}\qquad \dfrac{\text{u ⟶ v}}{\text{l + u ⟶ l + v}}\;\textsf{InR}`

Pair has no premise: for every expression $`d`, $`T(T(d))` may become $`d`. InT reads “if $`u` rewrites to $`v` in one step, then $`T(u)` rewrites to $`T(v)`”. InL rewrites the left operand of an addition and keeps the right operand $`r`; InR rewrites the right operand and keeps the left operand $`l`. No rule applies to a literal or a variable, and each use erases one pair.

Here are derivations for four expressions. The first uses Pair at the root with $`d=x+⟨B⟩`. The second puts Pair with $`d=x` above InR.

$$`\dfrac{}{\text{T(T(x+⟨B⟩)) ⟶ x+⟨B⟩}}\;\textsf{Pair}\qquad \dfrac{\dfrac{}{\text{T(T(x)) ⟶ x}}\;\textsf{Pair}}{\text{⟨B⟩+T(T(x)) ⟶ ⟨B⟩+x}}\;\textsf{InR}`

The expression $`T(T(T(x)))` has two derivations of the same judgment: Pair at the root with $`d=T(x)`, or Pair under InT with $`d=x`. The rules do not say which pair to erase, so the two derivations are two _positions_. Here both give $`T(x)`.

$$`\dfrac{}{\text{T(T(T(x))) ⟶ T(x)}}\;\textsf{Pair}\qquad \dfrac{\dfrac{}{\text{T(T(x)) ⟶ x}}\;\textsf{Pair}}{\text{T(T(T(x))) ⟶ T(x)}}\;\textsf{InT}`

In $`T(T(x))+T(T(y))` the two positions give different expressions. Erasing on the left gives $`x+T(T(y))`, and erasing on the right gives $`T(T(x))+y`. The number of derivations counts positions; the number of results counts the different expressions they produce.

$$`\dfrac{\dfrac{}{\text{T(T(x)) ⟶ x}}\;\textsf{Pair}}{\text{T(T(x))+T(T(y)) ⟶ x+T(T(y))}}\;\textsf{InL}\qquad \dfrac{\dfrac{}{\text{T(T(y)) ⟶ y}}\;\textsf{Pair}}{\text{T(T(x))+T(T(y)) ⟶ T(T(x))+y}}\;\textsf{InR}`

# Why the rules do not change the result
%%%
tag := "rule-soundness"
%%%

A derivation of a step starts from Pair, which gives the judgment for the place where the pair is erased. InT, InL and InR then apply that judgment to the enclosing expressions. So the proof needs two facts. The erased place keeps its result (Lemma 4.3). An expression keeps its result when one of its subexpressions is replaced by an equivalent one (Lemma 4.4).

*Lemma 4.3 (One pair of transposes).* For every expression $`d`, $`T(T(d))≈d`.

_Proof._ Fix $`ρ`. By the transpose equation used twice, $`\mathrm{eval}\ ρ\ (T(T(d)))` is $`\mathrm{eval}\ ρ\ d` with $`τ` applied twice to a successful value. The proof looks only at the result of $`d`, not at its form, so there are two cases.

_Case $`\mathrm{error}(δ)`._ A transpose passes the error on unchanged, so both sides are $`\mathrm{error}(δ)`.

_Case $`\mathrm{ok}(m)`._ The left side is $`\mathrm{ok}(τ(τ(m)))`, which is $`\mathrm{ok}(m)` by Theorem 1.5. □

For $`d=x+⟨B⟩` the two cases are the two environments of the introduction: $`\mathrm{ok}(S)` in $`ρ_A` and the error $`\mathrm{mismatch}(3×1,\,2×3)` in $`ρ_D`.

*Lemma 4.4 (Congruence).* If $`u≈v`, then (ⓐ) $`T(u)≈T(v)`, (ⓑ) $`u+r≈v+r` for every $`r`, and (ⓒ) $`l+u≈l+v` for every $`l`.

_Proof._ Fix $`ρ`. The assumption gives $`\mathrm{eval}\ ρ\ u=\mathrm{eval}\ ρ\ v`.

(ⓐ) The result of $`T(u)` depends only on the result of $`u`, and the two results are equal.

(ⓑ) The result of $`u+r` depends only on the result of $`u`, the result of $`r` and the shape check, in that order. Replacing the first by the equal result of $`v` changes nothing.

(ⓒ) _If $`l` fails with $`δ`,_ both $`l+u` and $`l+v` end with $`\mathrm{error}(δ)` without evaluating the right. _If $`l` gives a matrix $`a`,_ the computation goes on to the equal results of $`u` and $`v`. □

The two cases of (ⓒ) matter when the right operand is rewritten. In $`(⟨B⟩+⟨D⟩)+T(T(x))` the left operand fails with $`\mathrm{mismatch}(2×3,\,3×1)` in every environment, so the right is never evaluated and its rewrite cannot show. In $`⟨B⟩+T(T(x))` the left succeeds, and the right side reaches the shape check with the same matrix before and after the rewrite.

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

:::annotatedFormula
$`u = \mathrm{plug}\ C\ (T(T(d))),\quad v = \mathrm{plug}\ C\ d \;\Longrightarrow\; (u \longrightarrow v) \;\Longrightarrow\; (u \approx v)`

*Local redex (`Pair`)*: erases $`T(T(d)) \longrightarrow d` at the hole, justified by `trans_trans` both when `eval ρ d` is `.ok m` (via `transpose_twice`) and when it is `.error δ` (propagated unchanged).

*Context lifting (`InT`, `InL`, `InR`)*: carries `u ≈ v` upward through every surrounding `.trans` and `.add` constructor without altering which operand fails first.
:::

*Proof strategy.* Prove `Rewrites.sound` by *rule induction* on the rewrite derivation `h : Rewrites u v` (`induction h with`). Separating the proof into one local equivalence lemma (`trans_trans : T(T(d)) ≈ d`) and three one-layer congruence lemmas (`congr_trans`, `congr_addL`, `congr_addR`) keeps each branch of the induction to a single `exact`: the base rule `pair` invokes `trans_trans`, while `inT`, `inL`, and `inR` feed the child induction hypothesis `ih` straight into the matching congruence lemma.

*Theorem 4.5 (Soundness of the rules).* If $`u⟶v` then $`u≈v`.

_Proof._ By rule induction on the derivation of $`u⟶v`, as in Theorem 3.2: one case per rule, with an induction hypothesis for the premise.

_Case Pair._ Lemma 4.3 gives $`T(T(d))≈d`.

_Cases InT, InL and InR._ The induction hypothesis is $`u≈v`, and Lemma 4.4 (ⓐ), (ⓑ) or (ⓒ) gives $`T(u)≈T(v)`, $`u+r≈v+r` or $`l+u≈l+v`. □

# Rules and equivalence in Lean
%%%
tag := "rules-in-lean"
%%%

In Lean the four rules are the constructors `pair`, `inT`, `inL` and `inR` of the inductive predicate `Rewrites`, in the same form as `Evaluates` of Chapter 3. A premise becomes an argument and the conclusion becomes the type. The `r` of `inL` and the `l` of `inR` do not occur in the premise, so they are explicit.

```lean (name := Rewrites)
inductive Rewrites : Expr → Expr → Prop where
  | pair (d : Expr) : Rewrites (.trans (.trans d)) d
  | inT {u v : Expr} : Rewrites u v → Rewrites (.trans u) (.trans v)
  | inL {u v : Expr} (r : Expr) : Rewrites u v → Rewrites (.add u r) (.add v r)
  | inR (l : Expr) {u v : Expr} : Rewrites u v → Rewrites (.add l u) (.add l v)
```

The rules form a relation rather than a function because they do not fix the position. Several steps can start from one expression, and soundness must hold whichever is chosen. The optimizer of §5.1 is a function that fixes the positions. A hand derivation becomes a term of constructors, and Lean fills each underscore from the conclusion.

```lean (name := derivations)
example : Rewrites bigE sumExpr := .pair _

example : Rewrites (.add (.lit B) (.trans (.trans (.var "x")))) swapExpr :=
  .inR _ (.pair _)

example : Rewrites (.trans (.trans (.trans (.var "x")))) (.trans (.var "x")) := .pair _

example : Rewrites (.trans (.trans (.trans (.var "x")))) (.trans (.var "x")) :=
  .inT (.pair _)
```

In `.inR _ (.pair _)` the first underscore is the left expression $`⟨B⟩` and the second is $`d=x`. The last two examples are different terms of the same judgment, the two positions of §4.2.

Lemma 4.3 proves `eval ρ (T (T d)) = eval ρ d` for an arbitrary `ρ`.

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

`simp only [eval]` unfolds both transposes, so the goal wraps `eval ρ d` in two `do` blocks. `cases eval ρ d with` splits on a computed value, not on a variable, and replaces every occurrence of that expression in the goal. In the success branch, the `do` blocks compute over `ok`. `change` restates the goal in this form, which is equal by definition, and `rw` can then use Theorem 1.5.

Each part of Lemma 4.4 is the single line `simp only [eval, h ρ]`. It unfolds `eval` and replaces `eval ρ u` by `eval ρ v`, using `h ρ`. The two cases of (ⓒ) need no separate treatment: after unfolding, the two sides differ only where the result of `u` or `v` appears.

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

In the proof of Theorem 4.5, `induction h with` creates one goal per constructor. Each closes with one of the two lemmas.

```lean (name := Rewrites_sound)
theorem Rewrites.sound {u v : Expr} (h : Rewrites u v) : u ≈ v := by
  induction h with
  | pair d => exact trans_trans d
  | inT _ ih => exact congr_trans ih
  | inL r _ ih => exact congr_addL r ih
  | inR l _ ih => exact congr_addR l ih
```

The table shows the goal of each case. The table omits the premise `step : Rewrites …` of each In case, because only its induction hypothesis is used. Lean marks the names `u` and `v` of the premise with a dagger and writes `l.add u` for `Expr.add l u`; the table drops the dagger.

:::table +header
*
  * Case
  * Induction hypothesis
  * Goal
  * Closed by
*
  * `pair d`
  * none
  * `⊢ d.trans.trans ≈ d`
  * `trans_trans d`
*
  * `inT`
  * `ih : u ≈ v`
  * `⊢ u.trans ≈ v.trans`
  * `congr_trans ih`
*
  * `inL r`
  * `ih : u ≈ v`
  * `⊢ u.add r ≈ v.add r`
  * `congr_addL r ih`
*
  * `inR l`
  * `ih : u ≈ v`
  * `⊢ l.add u ≈ l.add v`
  * `congr_addR l ih`
:::

```lean -show
#guard observe ρD (.add (.lit B) (.trans (.trans (.var "x")))) ==
  .error (.shapeMismatch (2, 3) (3, 1))
#guard observe ρA (.add (.add (.lit B) (.lit D)) (.trans (.trans (.var "x")))) ==
  .error (.shapeMismatch (2, 3) (3, 1))
#guard observe ρA (.add (.add (.lit B) (.lit D)) (.var "x")) ==
  .error (.shapeMismatch (2, 3) (3, 1))
```

# Contexts and many steps
%%%
tag := "contexts-and-steps"
%%%

The three In rules record, one layer at a time, the path from the root down to the erased pair. Writing that path down as an expression with a hole gives a second reading of one step. Chaining steps then gives the soundness of a whole rewrite sequence.

*Definition 4.6 (Context and filling).* A *context* is an expression with one hole $`□`, given by $`C ::= □ \mid T(C) \mid C+e \mid e+C`. The filling $`C[u]` puts the expression $`u` in the hole.

For example, if $`C=⟨B⟩+T(□)` then $`C[T(x)]=⟨B⟩+T(T(x))` and $`C[x]=⟨B⟩+T(x)`. In Lean a context is an inductive type and $`C[u]` is `plug C u`.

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

*Theorem 4.7 (Rules in context form).* (a) $`u⟶v` holds if and only if $`u=C[T(T(d))]` and $`v=C[d]` for some context $`C` and expression $`d`. (b) If $`u≈v`, then $`C[u]≈C[v]` for every context $`C`.

_Proof._ (a) From rules to contexts, use rule induction. Pair gives $`C=□`. In the case InT, the induction hypothesis gives $`C'` for the premise, and $`C=T(C')`. InL and InR give $`C=C'+r` and $`C=l+C'`. From contexts to rules, use induction on $`C`: the hole is Pair, and each layer adds InT, InL or InR. (b) Use induction on $`C`. The hole is the assumption itself, and each layer applies Lemma 4.4 (ⓐ), (ⓑ) or (ⓒ) to the induction hypothesis. □

Theorem 4.7 (b) with Lemma 4.3 gives $`C[T(T(d))]≈C[d]`, which is Theorem 4.5 read through contexts. The derivation $`⟨B⟩+T(T(x))⟶⟨B⟩+x` of §4.2 has $`C=⟨B⟩+□` and $`d=x`. The two derivations of $`T(T(T(x)))⟶T(x)` have $`C=□,\ d=T(x)` and $`C=T(□),\ d=x`.

The Lean proof of (a) follows the paper proof. Three tactics take the statement apart. `constructor` splits `↔` into two directions. `obtain` unpacks the `∃` and `∧` of the induction hypothesis. `rintro` introduces and unpacks the assumption at once, and its `rfl` patterns substitute the two equations.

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

```lean
example : ∃ (C : Ctx) (d : Expr),
    Expr.add (.lit B) (.trans (.trans (.var "x"))) = plug C (.trans (.trans d)) ∧
    swapExpr = plug C d := ⟨.addR (.lit B) .hole, .var "x", rfl, rfl⟩
```

```lean (name := congr_ctx)
theorem congr_ctx (C : Ctx) {u v : Expr} (h : u ≈ v) : plug C u ≈ plug C v := by
  induction C with
  | hole => exact h
  | trans c ih => exact congr_trans ih
  | addL c r ih => exact congr_addL r ih
  | addR l c ih => exact congr_addR l ih
```

One step erases one pair. To erase several, we chain steps.

*Definition 4.8 (Many steps).* $`u⟶^{*}v` holds when $`v` arises from $`u` by zero or more steps: $`e⟶^{*}e`, and if $`u⟶v` and $`v⟶^{*}w` then $`u⟶^{*}w`.

*Corollary 4.9 (Soundness of many steps).* If $`u⟶^{*}v` then $`u≈v`.

_Proof._ By induction on the sequence. Zero steps is reflexivity. A step followed by a sequence combines Theorem 4.5 and the induction hypothesis by transitivity. □

In Lean `Steps` is the inductive predicate with these two rules, and `Steps.sound` is the proof.

```lean (name := Steps)
inductive Steps : Expr → Expr → Prop where
  | refl (e : Expr) : Steps e e
  | step {u v w : Expr} : Rewrites u v → Steps v w → Steps u w

theorem Steps.sound {u v : Expr} (h : Steps u v) : u ≈ v := by
  induction h with
  | refl e => exact equiv_refl e
  | step r _ ih => exact equiv_trans r.sound ih
```

The two one-step results of $`T(T(x))+T(T(y))` in §4.2 are different expressions. `two_results_differ` proves this with `intro h; cases h`: the left operands of the two additions start with different constructors, so the equation has no case. Both paths still reach $`x+y` in two steps, as the last two examples show. That the paths meet again holds for this expression; it is not a theorem about every rewriting system (§5.5.2).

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

# Going further
%%%
tag := "ch04-going-further"
%%%

The main line ends with Corollary 4.9. This section tests Definition 4.1 at its edges, looks at a rule written wrongly, reads rewriting backwards by inversion, and notes a pitfall of Lean's dot notation.

## Four edge cases of equivalence
%%%
tag := "strange-equivalences"
%%%

Before reading on, predict on paper whether each statement is true, with a one-line reason.

1. $`T(⟨B⟩+⟨D⟩)≈⟨B⟩+⟨D⟩`
1. $`x+⟨B⟩≈⟨B⟩+x`
1. $`T(x)+T(y)≈T(x+y)`
1. $`⟨Z_{0×3}⟩≈⟨Z_{0×0}⟩`, where $`Z_{r×c}` is an $`r×c` matrix; with 0 rows it has no entries.

*1 is true.* $`⟨B⟩+⟨D⟩` fails with $`\mathrm{mismatch}(2×3,\,3×1)` in every environment, and the transpose passes that error on. Erasing a single transpose is wrong in general, but here it happens to keep the result. Unfolding the definitions makes both sides the same term, so the proof is `rfl`.

```lean (name := strange1)
theorem strange1 :
    Expr.trans (.add (.lit B) (.lit D)) ≈ Expr.add (.lit B) (.lit D) :=
  fun _ => rfl
```

*2 is false.* §4.1 showed that the two errors in $`ρ_D` name the shapes in opposite orders.

*3 is false.* In $`ρ_A` the left side adds $`τ(A)` (3×2) and $`τ(D)` (1×3) and fails with $`\mathrm{mismatch}(3×2,\,1×3)`. On the right, $`A+D` fails with $`\mathrm{mismatch}(2×3,\,3×1)`, and the transpose passes it on. Both fail, with different errors.

```lean (name := strange3)
def distLeft : Expr := .add (.trans (.var "x")) (.trans (.var "y"))
def distRight : Expr := .trans (.add (.var "x") (.var "y"))

theorem not_equiv_dist : ¬ distLeft ≈ distRight :=
  not_equiv_of_observe (ρ := ρA) (by decide)
```

Other inputs behave differently, as the table shows.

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

If both inputs are $`r×c`, both sides succeed with a $`c×r` matrix whose entry at $`(i,j)` is $`x[j,i]+y[j,i]`. If the shapes $`p` and $`q` differ, so do their transposes $`p^{⊤}` and $`q^{⊤}`. Then the left side fails with $`\mathrm{mismatch}(p^{⊤},q^{⊤})` and the right side with $`\mathrm{mismatch}(p,q)`. The errors agree only when both inputs are square. So distributing a transpose over an addition is not sound under Definition 4.1. The definition also promises the shapes in an error.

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

*4 is false.* Both matrices print as the empty list of rows, but the number of columns is part of the value, 3 against 0. A context tells them apart: $`⟨Z_{0×3}⟩+⟨Z_{0×3}⟩` succeeds with a $`0×3` matrix, while $`⟨Z_{0×3}⟩+⟨Z_{0×0}⟩` fails with $`\mathrm{mismatch}(0×3,\,0×0)`.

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

Definition 4.1 compares more than values. It also compares whether there is an error, the order of the shapes in it, and the shape of an empty matrix.

## A wrongly written rule
%%%
tag := "wrong-rule"
%%%

Suppose Pair were written as $`T(d)⟶d`. One step by this rule erases a single outer transpose, whatever lies under it. This single rule already gives a counterexample to soundness. The function `badDrop` of §5.4 makes the same mistake at every transpose the optimizer visits. With $`d=x` in $`ρ_A`, the left side has the 3×2 value $`τ(A)` and the right side the 2×3 value $`A`, so the Pair case of Theorem 4.5 fails. Reading the rules aloud before proving anything catches such a slip.

Lean catches it as well. `BadRewrites` has only the wrong rule. If it were sound, applying it with $`d=x` would give $`T(x)≈x`, and the observations in $`ρ_A` differ.

```lean (name := badPair)
inductive BadRewrites : Expr → Expr → Prop where
  | pair (d : Expr) : BadRewrites (.trans d) d

theorem BadRewrites.not_sound : ¬ ∀ {u v : Expr}, BadRewrites u v → u ≈ v := by
  intro h
  exact not_equiv_of_observe (ρ := ρA) (by decide) (h (BadRewrites.pair (.var "x")))
```

## A step with only one result
%%%
tag := "one-result"
%%%

Inversion, as in Chapter 3, reads backwards which rules can end a judgment. No rule ends with a variable on the left: the left sides have only the forms `.trans (.trans d)`, `.trans u`, `.add u r` and `.add l u`. So `nomatch h` closes `h : Rewrites (.var x) v` with no case. Exercise [C04-CONTEXT](chapter-04/index.html#C04-CONTEXT) (Reading through contexts) uses this lemma.

```lean (name := leaf_stuck)
theorem leaf_stuck (x : String) (v : Expr) : ¬ Rewrites (.var x) v :=
  fun h => nomatch h
```

A step from $`T(u)` ends with Pair, and then $`u=T(d)` and the result is $`d`, or with InT, and then the result is $`T(w)` with $`u⟶w`. `rewrites_trans_inv` states these two choices as a disjunction. In the `pair` branch we write `_` instead of `d`, because `cases` merges `d` into `v` when it solves the index $`v=d`.

```lean (name := rewrites_trans_inv)
theorem rewrites_trans_inv {u v : Expr} (h : Rewrites (.trans u) v) :
    (∃ d, u = .trans d ∧ v = d) ∨ (∃ w, v = .trans w ∧ Rewrites u w) := by
  cases h with
  | pair _ => exact .inl ⟨_, rfl, rfl⟩
  | inT h₁ => exact .inr ⟨_, rfl, h₁⟩
```

Applying this inversion three times shows that every step from $`T(T(T(x)))` gives $`T(x)`. Pair gives $`T(x)` at once. InT leads to a second inversion on $`T(T(x))`, which again gives $`T(x)` by Pair or leads by InT to $`T(x)`. There Pair would need $`x=T(d)`, and InT would need a step from the leaf $`x`. `rcases` splits the disjunction and unpacks the existential in one go.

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

A single result is special to this expression. In $`T(T(x))+T(T(y))` the result depends on the position.

## Dot notation in statements
%%%
tag := "dot-notation"
%%%

If both sides of `≈` start with a dot, as in `.trans (.trans d) ≈ .var x`, Lean cannot determine their type and reports “Invalid dotted identifier notation: The expected type of `.trans` could not be determined”. Writing `Expr.` on one side fixes the type, which is why `trans_trans` and `congr_trans` start with `Expr.trans`. The goal `u ≈ v` unfolds to `∀ ρ, …` by definition, so `intro ρ` works without unfolding `≈` first.

# Summary
%%%
tag := "ch04-summary"
number := false
%%%

The numbered definitions and theorems of this chapter:

:::table +header
*
  * Number
  * Statement
  * Lean name
*
  * Definition 4.1
  * Two expressions are equivalent when they give the same value or the same first error in every environment.
  * `Equiv` (`≈`), `equiv_refl`, `equiv_symm`, `equiv_trans`
*
  * Definition 4.2
  * Four rules erase one pair of adjacent transposes at one place.
  * `Rewrites`
*
  * Lemma 4.3
  * $`T(T(d))≈d`.
  * `trans_trans`
*
  * Lemma 4.4
  * Replacing a subexpression by an equivalent one gives an equivalent expression.
  * `congr_trans`, `congr_addL`, `congr_addR`
*
  * Theorem 4.5
  * Every rewrite step keeps the result.
  * `Rewrites.sound`
*
  * Definition 4.6
  * Contexts with one hole, and filling the hole.
  * `Ctx`, `plug`
*
  * Theorem 4.7
  * A step is an erasure inside a context, and equivalence holds in every context.
  * `rewrites_iff_ctx`, `congr_ctx`
*
  * Definition 4.8, Corollary 4.9
  * Zero or more steps, and their soundness.
  * `Steps`, `Steps.sound`
:::

The Lean constructs of this chapter, in the order of the sections. The last column says whether a construct is new here or applies one from an earlier chapter in a new way.

:::table +header
*
  * Construct
  * What it does
  * Status
*
  * `instance : HasEquiv Expr`
  * Connects `Equiv` to the core notation `≈`.
  * New
*
  * `fun ρ => …` as a proof
  * Proves a statement that starts with `∀ ρ` by a function from environments to proofs.
  * New
*
  * `.symm`, `.trans` on `h ρ`
  * Turn and chain the equation for one environment inside `fun ρ`.
  * Chapter 3, applied in §4.1
*
  * `Except.map`
  * Applies a function to a successful value and passes an error on unchanged.
  * New
*
  * `cases t with`, `t` a computed value
  * Splits on the result of `t` and changes every occurrence of `t` in the goal.
  * Chapter 2, applied in §4.4
*
  * `change`
  * Restates the goal in a form that is equal by definition, so that `rw` can match it.
  * New
*
  * `simp only [eval, h ρ]`
  * Unfolds a definition and rewrites with a hypothesis in one step.
  * Chapter 0, applied in §4.4
*
  * `constructor`, `obtain`
  * Split `↔` into two directions; unpack `∃` and `∧`.
  * Chapter 0, applied in §4.5
*
  * `rintro`
  * Introduces and unpacks at once.
  * New
*
  * `inductive Steps` with `refl` and `step`
  * Zero or more steps: the reflexive and transitive closure of a one-step relation.
  * New
*
  * `nomatch h`
  * Closes the goal when no constructor can build `h`.
  * New
*
  * `rcases`
  * Splits a disjunction and unpacks an existential at once.
  * New
*
  * `.inl`, `.inr`
  * Build either side of `∨`, as `Or.inl` and `Or.inr` do.
  * Chapter 0, applied in §4.6.3
:::

The last command lists the axioms that Theorem 4.5 relies on. Both are standard axioms of the Lean core, and a `sorry` left in a proof would add `sorryAx`.

```lean (name := axioms)
#print axioms Rewrites.sound
```

```leanOutput axioms
'Chapter04.Rewrites.sound' depends on axioms: [propext, Quot.sound]
```

::::proofExercise "Board exercise — Why x + y and y + x are not semantically equivalent"
Suppose an optimizer adds a commutativity rule `swapAdd : l + r ⟶ r + l` because integer matrix addition satisfies `a + b = b + a` whenever shapes match. Give two distinct environments that refute `x + y ≈ y + x` in different ways: (1) one where a single addition flips the shapes inside `EvalError`, and (2) one on a larger expression `(x + z) + (y + z)` where commuting the outer addition changes *which* subexpression's error is reported.

1. In environment `ρ` with `x ↦ D` ($`3\times 1`) and `y ↦ B` ($`2\times 3`), `eval ρ (x + y)` returns `.error (.shapeMismatch (3, 1) (2, 3))`, whereas `eval ρ (y + x)` returns `.error (.shapeMismatch (2, 3) (3, 1))`. The ordered pair inside `EvalError` reverses!
2. Set `x ↦ A` ($`2\times 3`), `y ↦ τ(A)` ($`3\times 2`), and `z ↦ D` ($`3\times 1`). Then `(x + z) + (y + z)` fails on the left with `.shapeMismatch (2, 3) (3, 1)`, whereas the commuted `(y + z) + (x + z)` fails first on `y + z` with `.shapeMismatch (3, 2) (3, 1)`. Commuting additions breaks left-first error preservation in both ways.
::::

# Further reading
%%%
tag := "ch04-further"
number := false
%%%

* The companion textbook _Programming Languages_, online edition, [Chapter 6, “Program Equivalence and Congruence”](https://maokami.github.io/programming-languages/chapter-06/index.html), §6.1 “When are two programs the same?”, §6.4 “Congruence: replacement in any position” and §6.5 “Three notions of sameness” (read 2026-12-19). Equivalence, contexts and congruence for an imperative language.
* Anne Baanen, Alexander Bentkamp, Jasmin Blanchette, Xavier Généreux, Johannes Hölzl and Jannis Limperg, [_The Hitchhiker's Guide to Logical Verification_](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf), 2026 desktop edition, §6.3 “Rule Induction”, §10.1 “Hoare Triples” and §11.8 “Application to Program Equivalence”. Rule induction in Lean, the “bizarre but interesting” triples that inspired §4.6.1, and congruence rules for program equivalence.

# Exercises
%%%
tag := "ch04-exercises"
number := false
%%%

These are hand calculations, counterexamples and short Lean proofs that use the definitions of the main text directly. Write on paper first, before you solve them in Lean. Copying a starter file and running the checker work as described at the head of the [Chapter 1 exercises](chapter-01/index.html#ch01-exercises).

## C04-CONTEXT · Reading through contexts ★★
%%%
tag := "C04-CONTEXT"
%%%

Theorem 4.7 reads a derivation as a pair of a context $`C` and an expression $`d`. Find these pairs for two expressions other than those of §4.5.

1. In $`T(⟨B⟩+T(T(x)))` the pair to erase is inside the right operand of the addition, and the whole addition sits under one layer of transpose. Choose the context `ctxN` and the expression `dN` (`ex2a`), and write the derivation term of the same judgment as well (`ex2a_rewrites`).
1. $`T(T(y))+T(T(T(x)))` has three positions where a rule applies. For each position write the pair of a context and an expression (`ctxL` and `dL`, `ctxR` and `dR`, `ctxI` and `dI`) (`ex2b`), and count how many different expressions result after one step. The two positions on the right give the same expression (`ex2b_same`), and the position on the left gives a different one (`ex2b_differ`).
1. $`T(x)+T(y)` cannot be rewritten in any way. Show this by inversion (`ex2c`).

```
cp -n exercises/04/C04-CONTEXT.lean MyC04Context.lean
python3 check_exercise.py C04-CONTEXT MyC04Context.lean
```

Hint: a context is the path from the root down to the hole. For `ex2c`, take the assumption with `intro h`; one `cases h` leaves `inL` and `inR`, and one more `cases` inside leaves a step from a variable, which `leaf_stuck` of §4.6.3 rules out.

[Solution ↓](chapter-04/index.html#sol-C04-CONTEXT)

## C04-PROBE · Inputs that expose a defect ★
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

Hint: after `dupLeft` the expression is $`x+x`. When do $`A+y` and $`A+A` succeed with the same shape, and when does only one of them succeed?

[Solution ↓](chapter-04/index.html#sol-C04-PROBE)

# Homework
%%%
tag := "ch04-homework"
number := false
%%%

These problems extend the language and the rules. Copying a starter file and checking it work as in the exercises.

## C04-WRAP · Two transposes around every variable ★★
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

Hint: in the variable branch the sequence `.step (.pair _) (.refl _)`, which uses Pair once, is enough. In the other branches, put the induction hypotheses into the given lemmas.

[Solution ↓](chapter-04/index.html#sol-C04-WRAP)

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
