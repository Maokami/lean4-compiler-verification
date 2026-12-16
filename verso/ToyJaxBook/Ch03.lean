import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Ch02

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Big-Step Semantics and Rule Induction" =>
%%%
tag := "ch03"
file := "chapter-03"
%%%

:::chapterGuide
*In this chapter.* Define eight first-error evaluation rules as an inductive predicate, prove by rule induction and structural induction that they correspond to the evaluator `eval`, and read premises back from a derivation by inversion.

*Prerequisites.* Chapter 2 expressions with addition, results and errors, and `eval`.

*Next.* Chapter 4 defines semantic equivalence and proves that rules erasing a pair of transposes preserve both values and first errors.
:::

*Lean 4* · [ToyJaxBook.Core.Ch03](lean/Ch03.html) (rules and derivations) · [All Lean sources](lean/index.html)

If the value function of Chapter 1 is an idealized calculator, the evaluation rules of this chapter are its receipt. The receipt records the matrix or error obtained when the calculation ends, and also which results of subexpressions were needed to obtain it. We read the receipt from the bottom up to check the result, and then prove that the evaluation function can always produce the same receipt. By the end of the chapter you can write the success or failure of an expression with addition as a derivation tree, translate the rules into an inductive predicate in Lean, and prove that they agree with the evaluation function.

We read the judgment $`ρ⊢e⇓R` as “evaluating the expression $`e` in the environment $`ρ` yields the result $`R`”. The right of $`⇓` can be a success or an error. The notation follows the evaluation judgment and the correspondence theorem of PL Chapter 1, and the big-step semantics in Section 9.3 of _The Hitchhiker’s Guide to Logical Verification_. A single judgment connects an expression with its final result. The computation needed in between appears as premises in the next section.

```lean -show
namespace Chapter03

open Chapter01 (Matrix shape transpose transpose_twice sample column view)
open Chapter01 (scaleMatrix transpose_scale)
open Chapter02
```

# Eight evaluation rules
%%%
tag := "evaluation-rules"
%%%

Above the horizontal line we write the judgments that must be established first, or the conditions to check; below it, the judgment they give. If nothing is above the line, the conclusion can be written without any other evaluation judgment. A letter that occurs several times in one rule denotes the same thing each time. In particular, the environment $`ρ` of the premises appears unchanged in the conclusion.

*Definition 3.1 (First-error evaluation).* $`ρ⊢e⇓R` means that the judgment can be derived as a conclusion by finitely many uses of the following eight rules. $`τ` is the matrix transposition of Definition 1.2. In the addition rules, when two values $`a,b` have the same shape, $`\mathrm{sum}(a,b)` is the entrywise sum defined in §2.1. $`\mathrm{shape}(a)` is the shape of $`a`, its numbers of rows and columns in that order.

$$`\dfrac{}{ρ⊢⟨m⟩⇓\mathrm{ok}(m)}\;\textsf{Lit}\qquad \dfrac{}{ρ⊢x⇓\mathrm{ok}(ρ(x))}\;\textsf{Var}`

_Lit_ takes the matrix out of a literal. _Var_ reads a name in the environment. Because the environment gives a value for every name, neither rule has an error case. Names do not have fixed shapes. In two environments, the conclusion of _Var_ can give different matrices for the same $`x`.

$$`\dfrac{ρ⊢e⇓\mathrm{ok}(m)}{ρ⊢T(e)⇓\mathrm{ok}(τ(m))}\;\textsf{T-ok}\qquad \dfrac{ρ⊢e⇓\mathrm{error}(d)}{ρ⊢T(e)⇓\mathrm{error}(d)}\;\textsf{T-err}`

The $`m` above the line of _T-ok_ is the result of the child expression. Whether the child is a literal or a large addition, one premise saying that it produced a matrix is enough to transpose. In _T-err_ the same $`d` appears above and below the line. $`d` is the record of a shape check performed earlier. No rule lets a transpose write a new shape into an error.

$$`\dfrac{ρ⊢l⇓\mathrm{error}(d)}{ρ⊢l+r⇓\mathrm{error}(d)}\;\textsf{L-err}\qquad \dfrac{ρ⊢l⇓\mathrm{ok}(a)\quad ρ⊢r⇓\mathrm{error}(d)}{ρ⊢l+r⇓\mathrm{error}(d)}\;\textsf{R-err}`

To conclude with _L-err_, a single derivation of the left failure is enough. The right expression $`r` remains below the line, but there is no premise about it above. To conclude with _R-err_, we need both a derivation of the left success and a derivation of the right failure. The left value $`a` does not appear in the conclusion. Its only job is to fill the premise that the left side has no error that should already have ended evaluation.

$$`\dfrac{ρ⊢l⇓\mathrm{ok}(a)\quad ρ⊢r⇓\mathrm{ok}(b)\quad \mathrm{shape}(a)=\mathrm{shape}(b)}{ρ⊢l+r⇓\mathrm{ok}(\mathrm{sum}(a,b))}\;\textsf{A-ok}\qquad \dfrac{ρ⊢l⇓\mathrm{ok}(a)\quad ρ⊢r⇓\mathrm{ok}(b)\quad p=\mathrm{shape}(a), q=\mathrm{shape}(b)\quad p≠q}{ρ⊢l+r⇓\mathrm{error}(\mathrm{mismatch}(p,q))}\;\textsf{A-dim}`

_A-ok_ and _A-dim_ have two judgments that produce matrices and one shape condition. Equal shapes means that each of the two axes is equal. If both are equal, every coordinate fits the entrywise sum of _A-ok_. If either differs, _A-dim_ creates a new error. The first shape of the pair always comes from $`a`, and the second always from $`b`.

Given an expression to prove something about, look first at its outermost node. If a conclusion about $`T(e)` is needed, the candidates are the two transpose rules. Which of them applies becomes clear once a judgment about the child is established. For $`l+r`, first establish the judgment for the left child. If its result is an error, only the left failure rule is needed. If it is a success, examine the result of the right side as well. Only when the right side also succeeds do we check whether the shapes are equal and choose one of the last two rules. The rules can be used to climb up from a fixed conclusion to its justification, and also to go down from small expressions to large ones to find a result.

The order in which two premises are written above the line does not itself fix the evaluation order. On paper, reading the lower premise first gives the same rule. The decision that expresses left-first evaluation is that the right error rule requires _a left success_ while the left error rule has _no right premise_. If both propagation rules dropped the success condition on the other side, two failing children could lead to two different conclusions. In §3.4 we prove, as a theorem, that this cannot happen with the present rules.

# Two derivations of the same expression
%%%
tag := "two-derivations"
%%%

In $`ρ_A` we first read $`x` to get $`A` and get $`B` from the literal. The two shapes $`2×3` are equal, so we can write the conclusion of _A-ok_. This conclusion becomes the premise of the first transpose, and the conclusion of the first transpose becomes the premise of the second. For the composition of the two transposes we use the matrix law of Theorem 1.3 to read $`τ(τ(S))` as $`S`.

$$`\dfrac{\dfrac{\dfrac{\dfrac{}{ρ_A⊢x⇓\mathrm{ok}(A)}\;\textsf{Var}\quad \dfrac{}{ρ_A⊢⟨B⟩⇓\mathrm{ok}(B)}\;\textsf{Lit}\quad 2×3=2×3}{ρ_A⊢x+⟨B⟩⇓\mathrm{ok}(S)}\;\textsf{A-ok}}{ρ_A⊢T(x+⟨B⟩)⇓\mathrm{ok}(τ(S))}\;\textsf{T-ok}}{ρ_A⊢E⇓\mathrm{ok}(τ(τ(S)))}\;\textsf{T-ok}`

The bottom judgment of this tree says in one line what was computed. The two leaves at the top remember where the entries came from. If someone asks why $`2` is in the second row and first column of $`S`, we climb up to _A-ok_ and find the $`1` of $`A` and the $`1` of $`B`. The fact that the two transposes restore that coordinate corresponds to the last two rules of the tree.

In $`ρ_D` the variable and the literal also both succeed. This time the $`3×1` of $`D` and the $`2×3` of $`B` differ. Write $`d=\mathrm{mismatch}(3×1,2×3)` for the error that first arises in _A-dim_. Each transpose around it gets a _T-err_.

$$`\dfrac{\dfrac{\dfrac{\dfrac{}{ρ_D⊢x⇓\mathrm{ok}(D)}\;\textsf{Var}\quad \dfrac{}{ρ_D⊢⟨B⟩⇓\mathrm{ok}(B)}\;\textsf{Lit}\quad 3×1≠2×3}{ρ_D⊢x+⟨B⟩⇓\mathrm{error}(d)}\;\textsf{A-dim}}{ρ_D⊢T(x+⟨B⟩)⇓\mathrm{error}(d)}\;\textsf{T-err}}{ρ_D⊢E⇓\mathrm{error}(d)}\;\textsf{T-err}`

After the last two rules, $`d` still contains the two shapes of the inner addition. The shape $`1×3` of $`T(D)` and the shape $`3×2` of $`T(B)` do not appear, because the transposes are not attached to each child of the addition but wait for the result of the addition. Even with two outer transposes in the failing derivation, the shape check still happens in only one place, at the addition.

Next put this failing expression on the left of an outer addition to form $`E+⟨A⟩`. In $`ρ_D`, attaching the derivation just above as the premise of _L-err_ finishes the job. The _Lit_ judgment for $`⟨A⟩` is true, but it is not part of that derivation. For $`⟨A⟩+E`, with the same $`E` on the right, we use _R-err_. Now we need both the judgment that the left literal was read and the judgment for the failing $`E`. Even when the two conclusions have the same error, the premises needed to reach them differ.

# The inductive predicate in Lean
%%%
tag := "evaluates-predicate"
%%%

Rule _A-ok_ of Definition 3.1 used one equation between shapes, but in Lean that premise splits into two equations, one for the row counts and one for the column counts. The `¬ (… ∧ …)` of _A-dim_ says that the two equations cannot both be obtained. Reading it as requiring rows _and_ columns to differ would give a wrong rule for the inputs of §2.1 that differ in only one axis.

We translate Definition 3.1 into `Evaluates`. The type of `Evaluates ρ e R` is `Prop`. We use the same `inductive` as for a data type that stores computed values, but this time the constructors build evidence for evaluation judgments. For example, `transError` takes a derivation in which the child produced `.error d` and builds a derivation of the judgment that the transpose expression produces the same error. A predicate whose possible derivations are fixed by constructors in this way is called an _inductive predicate_.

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

A function can be run on the entries of matrices, while an inductive predicate can point to the last rule used and to the derivations of its premises. For example, giving the function $`E` and $`ρ_D` produces the same shape error, but the result alone does not tell in which rule the error first arose. In the derivation, _A-dim_, which created the error, and _T-err_, which passed it on twice, are each one node. Conversely, the function lets us check large inputs without drawing derivation trees by hand.

Let us write the two derivations of §3.2 in Lean, with the inputs `ρA`, `ρD` and the expression `bigE` of §2.4.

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
theorem sum_error : Evaluates ρD sumExpr (.error dDB) :=
  .addMismatch (.var "x") (.lit B) (fun h => by cases h.1)

theorem example_error : Evaluates ρD bigE (.error dDB) :=
  .transError (.transError sum_error)
```

On two particular inputs, the derivation and the computation gave the same answer. Whether hand-drawn trees and the evaluator agree on every expression we now show with a general theorem.

# Correspondence between rules and computation
%%%
tag := "rules-and-computation"
%%%

Suppose someone claims about the failing $`E` that transposition also flips the shapes inside an error. If we accepted that claim, the conclusions of the evaluation rules could differ even when the function gives the same result. Conversely, if we forgot the error rule for differing columns, then for some expressions on which the function produces an error we could not build any derivation. We must check separately whether we can go from derivations to computation and whether we can come back from computation to derivations.

*Theorem 3.2 (Correspondence of rules and computation).* For every environment $`ρ`, expression $`e` and result $`R`, $`ρ⊢e⇓R` holds if and only if $`\mathrm{eval}\ ρ\ e=R`.

## From derivations to computation
%%%
tag := "derivation-to-eval"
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

`rw` unfolds the computation equation for the root of the current expression and rewrites the earlier result with the induction hypothesis. The final `rfl` of the left error case checks that the computation stops at the error in `bind`. In the cases that reach the right side, `simp only [Except.bind, ihR]` rewrites the second computation. In the last two cases, where that computation succeeds, only the shape-check equation remains. Chapter 4 also splits on the last rule of a given derivation and obtains an induction hypothesis for each premise.

## From computation to derivations
%%%
tag := "eval-to-derivation"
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

We combine the two directions as the two proofs of `↔`. The `h` that the right-hand proof `fun h => …` receives is the equation for the computed result. `h ▸ …` rewrites the result of a derivation, written as the left side of the equation, to the right side. In Lean, the “for every environment, expression and result” of Theorem 3.2 can be written `∀ ρ e R, Evaluates ρ e R ↔ eval ρ e = R`. In the theorem below, `ρ`, `e` and `R` are written as arguments after the name of the theorem.

```lean
theorem evaluates_iff {ρ : Env} {e : Expr} {R : Result} :
    Evaluates ρ e R ↔ eval ρ e = R := by
  exact ⟨Evaluates.toEval, fun h => h ▸ eval_has_derivation ρ e⟩
```

:::disclosure
Lean 4 formalization · `Chapter03.evaluates_iff`

The companion module `ToyJaxBook.Core.Ch03` proves the correspondence between `Evaluates` and `eval` in `evaluates_iff`. [View full proof](lean/Ch03.html#evaluates_iff).
:::

## Two corollaries
%%%
tag := "determinism-totality"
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

# What a derivation lets us read
%%%
tag := "reading-derivations"
%%%

Suppose the result of a transpose expression is $`\mathrm{error}(d)`. To see why the shapes inside the error stayed as they are, read the bottom rule of the derivation backwards. The expression in the conclusion is a transpose, so the last rule is _T-ok_ or _T-err_. The conclusion is a failure, which rules out _T-ok_. Reading the premise of the remaining _T-err_, we can extract a derivation in which the child produced the same $`\mathrm{error}(d)`. For $`E`, using this method twice reaches the error derivation of the inner addition.

```lean
theorem trans_error_inv {ρ : Env} {e : Expr} {d : Chapter02.EvalError}
    (h : Evaluates ρ (.trans e) (.error d)) : Evaluates ρ e (.error d) := by
  cases h with
  | transError hChild => exact hChild
```

`cases h with` splits on the last constructor that built `h`. The type of the derivation already records `.trans e` and `.error d`, so constructors that do not fit that form do not appear as cases. Such a proof is called _inversion_. The induction of §3.4 applied a general theorem repeatedly to premise derivations; here inversion only needs to extract one premise from the last rule.

Right-first rules are also deterministic and total. The correspondence can be shown by changing the proof of Theorem 3.2 so that the error cases of addition look at the right side first. The shape check after both values are obtained and the proofs for the other expressions carry over unchanged. The correspondence proof for right-first rules is left as an exercise. Semantic equivalence in Chapter 4 and the correctness theorem in Chapter 7 take the left-first results fixed in this chapter as their reference.

# Lean constructs introduced in this chapter
%%%
tag := "constructs-rules"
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
:::

The exercises are in the [Exercises](chapter-03/index.html#ch03-exercises) section and the homework is in the [Homework](chapter-03/index.html#ch03-homework) section.

# Exercises
%%%
tag := "ch03-exercises"
number := false
%%%

First write down coordinates or derivation trees by hand, then fill in the blanks. For each result, tell apart the rule where an error first arises and the rules that pass on an error that already exists. To install Lean and to copy and check a starter file, follow the practice guide at the start of the [Chapter 1 Exercises](chapter-01/index.html#ch01-exercises).

## C03-TRACE · Reading another failing derivation
%%%
tag := "C03-TRACE"
%%%

`practiceTree` is $`T(x+y)`. The successful environment gives `A` to both names. First write down the entries and the shape of the inner sum, then write the list of entries after the transpose in `traceOkAnswer`. The failing environment gives `D` to $`x` and `A` to $`y`. Starting from the two leaves, draw the derivation tree of `trace_failure`. Then mark in that derivation the horizontal line where the error arises and the one where the error is passed on.

In Lean, fill in `traceOkAnswer` and prove `trace_ok` and `trace_failure`.

```
cp -n exercises/03/C03-TRACE.lean MyC03Trace.lean
python3 check_exercise.py C03-TRACE MyC03Trace.lean
```

[Solution](chapter-03/index.html#sol-C03-TRACE)

:::disclosure
Hint · Write the derivation from the bottom up

The goal of `trace_failure` is the failure of a transpose expression. Which constructor produces such a conclusion? Which addition rule has to supply the conclusion its premise needs? `example_error` in §3.3 is a derivation of the same form.
:::

# Homework
%%%
tag := "ch03-homework"
number := false
%%%

All homework problems use `SExpr` and `seval` from the [Chapter 2 Homework](chapter-02/index.html#ch02-homework) and the rules `SEvaluates` below. Besides the eight rules of Definition 3.1, `SEvaluates` has two new rules for the scalar multiple `scale`.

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

## C03-BRANCH · Adding cases to Theorem 3.2
%%%
tag := "C03-BRANCH"
%%%

First write the rules in two lines. Separate the case where the child succeeds from the case where it fails, write the inference rules on paper, and below them write one computation step with `do`. Then compare with `scaleOk`, `scaleError` and `seval_scale`. Check whether the child's derivation is still required when the factor is 0.

The earlier cases of both directions are given. In the forward direction, write down for each new rule the induction hypothesis obtained from the premise derivation, then compute `seval_scale` with that equation. In the backward direction, split into two cases according to the computed result of the child and adapt the child's induction hypothesis to each branch. In Lean, fill in the three `sorry`.

```
cp -n exercises/03/C03-BRANCH.lean MyC03Branch.lean
python3 check_exercise.py C03-BRANCH MyC03Branch.lean
```

[Solution](chapter-03/index.html#sol-C03-BRANCH)

:::disclosure
Hint · Follow the transpose case

A scalar multiple also takes one child and changes only a successful matrix. In both directions, start from the transpose case and replace `seval_trans` with `seval_scale` and the transpose rules with the scalar rules. The scalar rules take the factor `a` as an explicit argument.
:::

## C03-ZERO · Before multiplying by 0
%%%
tag := "C03-ZERO"
%%%

$`0·(x+⟨B⟩)` produces the 2×3 zero matrix in $`ρ_A`. Consider a candidate change that makes it return the same 2×3 zero matrix in every environment. Explain, naming the rules, why $`ρ_D` refutes that candidate.

In Lean, prove in turn the success in $`ρ_A` and its entries, the failing derivation in $`ρ_D`, and that the result differs from the constant zero matrix.

```
cp -n exercises/03/C03-ZERO.lean MyC03Zero.lean
python3 check_exercise.py C03-ZERO MyC03Zero.lean
```

[Solution](chapter-03/index.html#sol-C03-ZERO)

:::disclosure
Hint · The child comes before the factor

The last rule of `zero_error` does not look at the factor. Build the derivation of the child addition in the same way as `sum_error` in §3.3. In `zero_const_differs`, take the assumption that the two results are equal and split it with `cases`.
:::

# Solutions
%%%
tag := "ch03-solutions"
number := false
%%%

## C03-TRACE
%%%
tag := "sol-C03-TRACE"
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

## C03-BRANCH
%%%
tag := "sol-C03-BRANCH"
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

## C03-ZERO
%%%
tag := "sol-C03-ZERO"
%%%

The candidate fails in $`ρ_D`. In the child addition, _A-dim_ (`addMismatch`) produces an error first. The failure rule for scalar multiples (`scaleError`) passes that error on, so no success can arise. The factor 0 is one of the factors this rule accepts. By the correspondence of [C03-BRANCH](chapter-03/index.html#C03-BRANCH), that error is the only result of the expression in $`ρ_D`.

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


```lean -show
end Chapter03
```
