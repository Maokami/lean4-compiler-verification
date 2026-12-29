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
*In this chapter.* Write the evaluation of Chapter 2 as eight inference rules, prove that the rules and the evaluator give the same results, and read the premises of a rule back from its conclusion.

*Prerequisites.* Chapter 2.

*Next.* Chapter 4 defines when two expressions have the same meaning and proves that erasing a pair of transposes keeps both values and first errors.
:::

*Lean 4* · [The Lean file of this chapter](lean/Ch03.html) · [All Lean sources](lean/index.html) · Module `Chapter03` · 5 exercises & homework (`C03-TRACE`–`C03-DET`)

:::keyTerms
Term :: Symbol / Lean :: Meaning :: First use
Judgment :: $`ρ ⊢ e ⇓ R` :: Relational claim `Evaluates ρ e R` that $`e` yields result $`R` in $`ρ` :: §3.1, §3.3
Derivation :: Proof tree of `Evaluates` :: Finite tree of rule applications whose root proves a judgment :: §3.2
Rule induction :: `induction h with` :: Induction over the 8 constructors of a derivation `h : Evaluates ρ e R` :: §3.4
Inversion :: `cases h with` :: Recovering the premises of the only rules that could conclude `h` :: §3.6
:::

The definition of a programming language often gives the meaning of each construct as an inference rule: from the results of the parts, the result of the whole. An interpreter computes the same results by recursion. A proof about a compiler may start from either description, but only after the two have been shown to agree.

*Do the evaluation rules give the same results as the evaluator?*

The evaluator `eval` of Chapter 2 is an idealized interpreter. In this chapter we describe the same interpreter by eight rules, each of which justifies the result of an expression by the results of its children. We translate the rules into an inductive predicate in Lean, prove that they agree with `eval` in both directions, and read premises back from a conclusion by inversion.

:::figureDiagram "ch03-eval-vs-derivation"
Two equivalent views of Toy JAX semantics: the recursive evaluator `eval` and the big-step inductive predicate `Evaluates` (`ρ ⊢ e ⇓ R`).
:::

:::table +header
*
  * Aspect
  * Recursive evaluator (`eval`)
  * Big-step inductive predicate (`Evaluates`, $`ρ ⊢ e ⇓ R`)
*
  * Lean form
  * Function `Env → Expr → Result`
  * Inductive family `Env → Expr → Result → Prop` with 8 constructors
*
  * Direct execution
  * Computes outputs directly with `#eval` and `rfl`
  * Lives in `Prop`; proofs construct or decompose derivation trees
*
  * Determinism & totality
  * Built in automatically because every Lean function returns one value
  * Must be proved (Corollary 3.4); broken rules can overlap or leave gaps
*
  * Primary proof superpower
  * Equational rewriting (`rw [eval_add]`) and structural induction on `e`
  * Rule induction (`induction h` splits success/error cases up front) and `cases h` inversion
:::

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

A *judgment* $`ρ⊢e⇓R` reads “in the environment $`ρ`, the expression $`e` evaluates to the result $`R`”. The result is a success or an error, as in Definition 2.2. A judgment connects an expression with its final result. The computations needed in between appear as the premises of rules.

Above the horizontal line of a rule we write the judgments that must be established first, or the conditions to check; below it, the judgment they give. If nothing is above the line, the conclusion can be written without any other evaluation judgment. A letter that occurs several times in one rule denotes the same thing each time. In particular, the environment $`ρ` of the premises appears unchanged in the conclusion.

*Definition 3.1 (First-error evaluation).* $`ρ⊢e⇓R` means that the judgment can be derived as a conclusion by finitely many uses of the following eight rules. $`τ` is the matrix transposition of Definition 1.1. In the addition rules, when two values $`a,b` have the same shape, $`\mathrm{sum}(a,b)` is their entrywise sum of Definition 2.1. $`\mathrm{shape}(a)` is the shape of $`a`, its numbers of rows and columns in that order.

$$`\dfrac{}{ρ⊢⟨m⟩⇓\mathrm{ok}(m)}\;\textsf{Lit}\qquad \dfrac{}{ρ⊢x⇓\mathrm{ok}(ρ(x))}\;\textsf{Var}`

_Lit_ takes the matrix out of a literal. _Var_ reads a name in the environment. Because the environment gives a value for every name, neither rule has an error case. Names do not have fixed shapes. In two environments, the conclusion of _Var_ can give different matrices for the same $`x`.

$$`\dfrac{ρ⊢e⇓\mathrm{ok}(m)}{ρ⊢T(e)⇓\mathrm{ok}(τ(m))}\;\textsf{T-ok}\qquad \dfrac{ρ⊢e⇓\mathrm{error}(d)}{ρ⊢T(e)⇓\mathrm{error}(d)}\;\textsf{T-err}`

The $`m` above the line of _T-ok_ is the result of the child expression. Whether the child is a literal or a large addition, one premise saying that it produced a matrix is enough to transpose. In _T-err_ the same $`d` appears above and below the line. $`d` is the record of a shape check performed earlier. No rule lets a transpose write a new shape into an error.

$$`\dfrac{ρ⊢l⇓\mathrm{error}(d)}{ρ⊢l+r⇓\mathrm{error}(d)}\;\textsf{L-err}\qquad \dfrac{ρ⊢l⇓\mathrm{ok}(a)\quad ρ⊢r⇓\mathrm{error}(d)}{ρ⊢l+r⇓\mathrm{error}(d)}\;\textsf{R-err}`

To conclude with _L-err_, a single derivation of the left failure is enough. The right expression $`r` remains below the line, but there is no premise about it above. To conclude with _R-err_, we need both a derivation of the left success and a derivation of the right failure. The left value $`a` does not appear in the conclusion. Its only job is to fill the premise that the left side has no error that should already have ended evaluation.

$$`\dfrac{ρ⊢l⇓\mathrm{ok}(a)\quad ρ⊢r⇓\mathrm{ok}(b)\quad \mathrm{shape}(a)=\mathrm{shape}(b)}{ρ⊢l+r⇓\mathrm{ok}(\mathrm{sum}(a,b))}\;\textsf{A-ok}\qquad \dfrac{ρ⊢l⇓\mathrm{ok}(a)\quad ρ⊢r⇓\mathrm{ok}(b)\quad p=\mathrm{shape}(a), q=\mathrm{shape}(b)\quad p≠q}{ρ⊢l+r⇓\mathrm{error}(\mathrm{mismatch}(p,q))}\;\textsf{A-dim}`

_A-ok_ and _A-dim_ have two judgments that produce matrices and one shape condition. Equal shapes means that each of the two axes is equal. If both are equal, every coordinate fits the entrywise sum of _A-ok_. If either differs, _A-dim_ creates a new error. The first shape of the pair always comes from $`a`, and the second always from $`b`.

To find a conclusion for a given expression, look first at its outermost node. For $`T(e)` the candidates are the two transpose rules, and the judgment for the child decides between them. For $`l+r`, first establish the judgment for the left child. If it is an error, _L-err_ is the only candidate. If it is a success, establish the judgment for the right child as well. Only when both succeed do we compare the shapes and choose _A-ok_ or _A-dim_.

The order in which two premises are written above the line does not itself fix the evaluation order. On paper, reading the right premise first gives the same rule. Left-first evaluation lives in the premises: the right error rule requires _a left success_, while the left error rule has _no right premise_. §3.7.1 shows what goes wrong when the success premise is dropped, and §3.6 proves that with the present rules each expression has exactly one result.

# Two derivations of the same expression
%%%
tag := "two-derivations"
%%%

A *derivation* is a finite tree of rule applications. Its root is the judgment it proves, and each premise of a rule is the root of a smaller derivation above it. We write two derivations for the running expression $`E=T(T(x+⟨B⟩))` of Chapter 2, one in each environment.

In $`ρ_A` we first read $`x` to get $`A` and get $`B` from the literal. The two shapes $`2×3` are equal, so we can write the conclusion of _A-ok_. This conclusion becomes the premise of the first transpose, and the conclusion of the first transpose becomes the premise of the second. For the composition of the two transposes we use the matrix law of Theorem 1.5 to read $`τ(τ(S))` as $`S`.

$$`\dfrac{\dfrac{\dfrac{\dfrac{}{ρ_A⊢x⇓\mathrm{ok}(A)}\;\textsf{Var}\quad \dfrac{}{ρ_A⊢⟨B⟩⇓\mathrm{ok}(B)}\;\textsf{Lit}\quad 2×3=2×3}{ρ_A⊢x+⟨B⟩⇓\mathrm{ok}(S)}\;\textsf{A-ok}}{ρ_A⊢T(x+⟨B⟩)⇓\mathrm{ok}(τ(S))}\;\textsf{T-ok}}{ρ_A⊢E⇓\mathrm{ok}(τ(τ(S)))}\;\textsf{T-ok}`

The bottom judgment of this tree says in one line what was computed. The two leaves at the top remember where the entries came from. If someone asks why $`2` is in the second row and first column of $`S`, we climb up to _A-ok_ and find the $`1` of $`A` and the $`1` of $`B`. The fact that the two transposes restore that coordinate corresponds to the last two rules of the tree.

In $`ρ_D` the variable and the literal also both succeed. This time the $`3×1` of $`D` and the $`2×3` of $`B` differ. Write $`d=\mathrm{mismatch}(3×1,2×3)` for the error that first arises in _A-dim_. Each transpose around it gets a _T-err_.

$$`\dfrac{\dfrac{\dfrac{\dfrac{}{ρ_D⊢x⇓\mathrm{ok}(D)}\;\textsf{Var}\quad \dfrac{}{ρ_D⊢⟨B⟩⇓\mathrm{ok}(B)}\;\textsf{Lit}\quad 3×1≠2×3}{ρ_D⊢x+⟨B⟩⇓\mathrm{error}(d)}\;\textsf{A-dim}}{ρ_D⊢T(x+⟨B⟩)⇓\mathrm{error}(d)}\;\textsf{T-err}}{ρ_D⊢E⇓\mathrm{error}(d)}\;\textsf{T-err}`

After the last two rules, $`d` still contains the two shapes of the inner addition. The shape $`1×3` of $`T(D)` and the shape $`3×2` of $`T(B)` do not appear, because the transposes are not attached to each child of the addition but wait for the result of the addition. Even with two outer transposes in the failing derivation, the shape check still happens in only one place, at the addition.

Two conclusions with the same error can need different premises. Put $`E` on the left of an outer addition: in $`ρ_D` the derivation above becomes the premise of _L-err_, and nothing about the right operand is needed. Put $`E` on the right instead, and _R-err_ also needs a derivation that the left operand succeeds. Exercise [C03-RULE](chapter-03/index.html#C03-RULE) asks for both trees.

# The inductive predicate in Lean
%%%
tag := "evaluates-predicate"
%%%

Rule _A-ok_ of Definition 3.1 used one equation between shapes, but in Lean that premise splits into two equations, one for the row counts and one for the column counts. The `¬ (… ∧ …)` of _A-dim_ says that the two equations cannot both be obtained. Reading it as requiring rows _and_ columns to differ would give a wrong rule for the inputs of §2.1 that differ in only one axis.

We translate Definition 3.1 into `Evaluates`. The type of `Evaluates ρ e R` is `Prop`. We use the same `inductive` as for a data type that stores computed values, but this time the constructors build evidence for evaluation judgments. For example, `transError` takes a derivation in which the child produced `.error d` and builds a derivation of the judgment that the transpose expression produces the same error. A predicate whose possible derivations are fixed by constructors in this way is called an *inductive predicate*.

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

Each rule of Definition 3.1 is one constructor. In a constructor, the types before the arrows are the premises of the rule, and the type after the last arrow is its conclusion. _Lit_ and _Var_ became `lit` and `var`, _T-ok_ and _T-err_ became `transOk` and `transError`, and _L-err_ and _R-err_ became `addLeftError` and `addRightError`. When both children succeed, _A-ok_ uses `addOk` and _A-dim_ uses `addMismatch`.

The premises show up in the arguments. `addLeftError` has a place for the right expression `r` but none for a derivation about it; the constructor needs `r` only to write its conclusion. `addRightError` has one more place, for the evidence that the left side became `.ok a`. Lean usually finds the arguments in curly braces from the premises or the goal. So when the error `d` is already written in the goal, we need not give it to the constructor again.

A function can be run on the entries of matrices, while an inductive predicate can point to the last rule used and to the derivations of its premises. For example, giving the function $`E` and $`ρ_D` produces the same shape error, but the result alone does not tell in which rule the error first arose. In the derivation, _A-dim_, which created the error, and _T-err_, which passed it on twice, are each one node. Conversely, the function lets us check large inputs without drawing derivation trees by hand.

Now the two derivations of §3.2 in Lean, with the inputs `ρA`, `ρD` and the expression `bigE` of §2.4. The inner sum of the successful derivation is built with `addOk`. The constructor needs a derivation for the variable, a derivation for the literal, and the equations for the two axes. The two `rfl` are evidence that on these inputs each axis computes to the same natural number on both sides. Then we use Theorem 1.5 to rewrite the result of the derivation obtained by transposing twice to `.ok S`.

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

On two particular inputs, the derivation and the computation gave the same answer. The next two sections prove that they agree on every expression.

# From derivations to computation
%%%
tag := "derivation-to-eval"
%%%

Suppose someone claims that a transpose also flips the shapes inside an error. Adding that claim as a rule would give $`E` in $`ρ_D` a conclusion that `eval` never returns. Conversely, if we forgot the error rule for differing columns, some expressions on which `eval` fails would have no derivation at all. The agreement therefore has two directions, and we prove each separately. This section goes from rules to computation.

:::annotatedFormula
$`\dfrac{\rho \vdash l \Downarrow \mathrm{ok}(a) \qquad \rho \vdash r \Downarrow \mathrm{error}(d)}{\rho \vdash l + r \Downarrow \mathrm{error}(d)}\;\textsf{R-err}`

*Left-success guard (`ρ ⊢ l ⇓ ok(a)`)*: even though `a` never appears below the line, requiring a witness `a` proves that the left operand did *not* fail first — encoding left-to-right order inside an order-free set of premises.

*Right failure (`ρ ⊢ r ⇓ error(d)`)*: supplies the exact `EvalError` propagated to `l + r`, contrasting with `L-err`, which requires *no* premise at all for `r`.
:::

*Proof strategy.* Bridging `Evaluates` and `eval` uses two complementary inductions because the input data differs in each direction. In Theorem 3.2 (`Evaluates.toEval`, $`\Rightarrow`), we are *given* a derivation `h : Evaluates ρ e R`, so we use *rule induction* (`induction h with`): each of the 8 branches already tells us whether children succeeded or failed, turning `eval ρ e` into `R` by immediate rewrites and Lemma 2.3. Conversely, in Theorem 3.3 (`eval_has_derivation`, $`\Leftarrow`), no derivation exists yet, so we use *structural induction* on the expression tree `e` (`induction e with`) and case-split on `eval ρ c` with `cases h : eval ρ c` to pick the matching rule constructor.

*Theorem 3.2 (From rules to computation).* For every environment $`ρ`, expression $`e` and result $`R`, if $`ρ⊢e⇓R` then $`\mathrm{eval}_ρ(e)=R`.

A derivation is given, so we prove the theorem by induction on the derivation. *Rule induction* proves a statement about every derivation with one case per rule. In the case of a rule we may assume the statement for the derivations of its premises, the induction hypotheses, and must prove it for the conclusion. Every derivation is a finite tree, so the cases cover every derivation. The structural induction of §2.5 followed the tree of an expression. Rule induction follows the tree of a derivation, and each case already says which child succeeded and which failed.

_Proof._ _Cases Lit and Var._ There are no premises and no hypotheses. The first two equations of Definition 2.4 give $`\mathrm{ok}(m)` and $`\mathrm{ok}(ρ(x))`.

_Cases T-ok and T-err._ The hypothesis is $`\mathrm{eval}_ρ(e)=\mathrm{ok}(m)` or $`\mathrm{eval}_ρ(e)=\mathrm{error}(d)`. With the first, the transpose equation gives $`\mathrm{ok}(τ(m))`. With the second, the computation stops at $`d` without transposing, which is the conclusion $`\mathrm{error}(d)`.

_Case L-err._ The only hypothesis is $`\mathrm{eval}_ρ(l)=\mathrm{error}(d)`. Case (1) of the addition equation gives $`\mathrm{error}(d)`. The right side is never evaluated, so no hypothesis about it is needed.

_Case R-err._ The hypotheses are $`\mathrm{eval}_ρ(l)=\mathrm{ok}(a)` and $`\mathrm{eval}_ρ(r)=\mathrm{error}(d)`, and case (2) gives $`\mathrm{error}(d)`.

_Cases A-ok and A-dim._ Both hypotheses give matrices, and case (3) leaves $`\mathrm{add}(a,b)`. For _A-ok_, the two axis equations of the rule and Lemma 2.3 (a) give $`\mathrm{ok}(\mathrm{sum}(a,b))`. For _A-dim_, the premise says that the two axis equations do not both hold, and Lemma 2.3 (b) gives the error with the shapes of $`a` and $`b` in that order. □

In Lean, `induction h with` on the derivation `h` produces one goal for each of the eight constructors. For each premise derivation it supplies an induction hypothesis, which is that premise's computation equation. The case `addLeftError` has one hypothesis `ih`. The cases from `addRightError` on have two, `ihL` and `ihR`.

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

`rw` unfolds the equation for the root and replaces a child computation by its hypothesis. In the cases that reach the right side, `simp only [Except.bind, ihR]` passes the left success on and rewrites the right computation too. In the last two cases only the shape check remains, and `addMatrices_ok` and `addMatrices_mismatch` of Lemma 2.3 close it. The table follows the goal of the case `addRightError`. Lean marks the names `l`, `r`, `a` and `d` with a dagger, and the table drops it and shortens `Except.ok` and `Except.error`.

:::table +header
*
  * Step
  * Goal
*
  * Start
  * `⊢ eval ρ (l.add r) = .error d`
*
  * `eval_add`
  * `⊢ ((eval ρ l).bind fun a => (eval ρ r).bind fun b => addMatrices a b) = .error d`
*
  * `ihL`
  * `⊢ ((.ok a).bind fun a => (eval ρ r).bind fun b => addMatrices a b) = .error d`
*
  * `simp only [Except.bind, ihR]`
  * No goals remain.
:::

The rewrite with `ihL` is the premise “the left side succeeds”. `Except.bind` then moves on to the right computation and keeps $`a` for the final `addMatrices`. `ihR` replaces that computation by `.error d`, and the inner `bind` passes the error on. Both sides become `.error d`. The value `a` drops out of the goal, just as it does not appear in the conclusion of _R-err_. Chapter 4 proves its rewrite rules sound by the same kind of induction.

# From computation to derivations
%%%
tag := "eval-to-derivation"
%%%

For the other direction no derivation is given, so we build one. We first show that every expression has a derivation of its own computed result. The equation $`\mathrm{eval}_ρ(e)=R` then turns that derivation into one of $`R`.

*Theorem 3.3 (From computation to rules).* For every environment $`ρ` and expression $`e`, $`ρ⊢e⇓\mathrm{eval}_ρ(e)`. Hence $`ρ⊢e⇓R` holds if and only if $`\mathrm{eval}_ρ(e)=R`.

_Proof._ By structural induction on $`e`, as in §2.5. For the leaves, _Lit_ and _Var_ derive $`\mathrm{ok}(m)` and $`\mathrm{ok}(ρ(x))`. For $`T(e)`, split on the computed result of $`e`. The induction hypothesis derives that result, and _T-ok_ or _T-err_ extends the derivation to the result of $`T(e)`.

For $`l+r`, follow the three cases of Definition 2.4. If $`l` fails, extend its derivation with _L-err_. The right hypothesis is not used. If $`l` gives $`\mathrm{ok}(a)` and $`r` fails, use _R-err_ with both derivations. If both succeed, compare the shapes and use _A-ok_ when both axes agree and _A-dim_ otherwise. For the second claim, Theorem 3.2 gives one direction. For the other, rewrite the conclusion of the first claim with the equation. □

In Lean, `cases h : eval ρ e with` splits on whether the result is a success or an error. In each branch it keeps the equation `h` between the computation and that result. `rw [h] at ih` uses it to rewrite the type of the hypothesis `ih`, so that the child's derivation has the result of the branch. In the addition case, `by_cases` asks whether both axis equations hold. Evidence of the conjunction gives the row equation as `.1` and the column equation as `.2`. Evidence of its negation is exactly the premise of `addMismatch`.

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

The two directions combine into one `↔`. Its anonymous constructor `⟨…, …⟩` takes the proof from left to right and then the proof from right to left. In the second, `h ▸ eval_has_derivation ρ e` rewrites the result `eval ρ e` in the type of the derivation with the equation `h : eval ρ e = R`.

```lean
theorem evaluates_iff {ρ : Env} {e : Expr} {R : Result} :
    Evaluates ρ e R ↔ eval ρ e = R := by
  exact ⟨Evaluates.toEval, fun h => h ▸ eval_has_derivation ρ e⟩
```

# Determinism, totality and inversion
%%%
tag := "determinism-totality"
%%%

A set of rules can give one expression two different results, as §3.7.1 shows, or none at all, if a rule is missing. With the present rules neither happens, and the two theorems above show it without a new induction.

*Corollary 3.4 (Determinism and totality).* (a) If $`ρ⊢e⇓R_1` and $`ρ⊢e⇓R_2`, then $`R_1=R_2`. (b) For every $`ρ` and $`e` there is a result $`R` with $`ρ⊢e⇓R`.

_Proof._ (a) Theorem 3.2 applied to both derivations gives $`R_1=\mathrm{eval}_ρ(e)=R_2`. (b) Take $`R=\mathrm{eval}_ρ(e)`. Theorem 3.3 gives the derivation. □

Determinism says that there is at most one result, and totality that there is at least one. Two successes agree in shape and in every entry, and two errors agree in their pair of shapes, order included. Totality covers failures too. For $`E` in $`ρ_D` the result that has a derivation is the shape error.

```lean
theorem evaluates_deterministic {ρ : Env} {e : Expr} {R₁ R₂ : Result}
    (h₁ : Evaluates ρ e R₁) (h₂ : Evaluates ρ e R₂) : R₁ = R₂ :=
  h₁.toEval.symm.trans h₂.toEval

theorem evaluates_total (ρ : Env) (e : Expr) : ∃ R, Evaluates ρ e R :=
  ⟨eval ρ e, eval_has_derivation ρ e⟩
```

`.symm` reverses the first equation, and `.trans` chains two equations with the same middle term. The anonymous constructor builds the evidence for `∃ R, …` from the result `eval ρ e` and a derivation of that result.

Sometimes we need less than a whole result: only the premises of the rule that ended a derivation. Suppose $`ρ⊢T(e)⇓\mathrm{error}(d)`. The last rule is a transpose rule, and _T-ok_ concludes a success, so it is _T-err_. Its premise is $`ρ⊢e⇓\mathrm{error}(d)`. Reading a derivation backwards in this way is called *inversion*.

*Lemma 3.5 (Inversion of a transpose error).* If $`ρ⊢T(e)⇓\mathrm{error}(d)`, then $`ρ⊢e⇓\mathrm{error}(d)`.

```lean
theorem trans_error_inv {ρ : Env} {e : Expr} {d : Chapter02.EvalError}
    (h : Evaluates ρ (.trans e) (.error d)) : Evaluates ρ e (.error d) := by
  cases h with
  | transError hChild => exact hChild
```

`cases h with` splits on the last constructor of the derivation `h`. Lean leaves out the constructors whose conclusion cannot have the form of `.trans e` with `.error d`, so only `transError` remains, and its premise is the result. Used twice on $`E` in $`ρ_D`, the lemma reaches the error derivation of the inner addition. Rule induction uses a statement for every premise, while inversion takes apart only the last rule. Homework [C03-DET](chapter-03/index.html#C03-DET) uses both.

# Going further
%%%
tag := "ch03-going-further"
%%%

The main line of the chapter is complete. This section looks at two other sets of rules: one that forgets the evaluation order, and one that evaluates the right side first.

## Rules that forget the order
%%%
tag := "forgetful-rules"
%%%

The rule _R-err_ asks for a left success. `EvaluatesLoose` drops that premise in one place only. It accepts every derivation of `Evaluates` and adds one rule: an addition may fail with the loose error of its right child, whatever its left child does. The other rules are not restated for the new judgment. _T-err_, for example, still needs a strict derivation of its child, so the new error stops at that addition.

```lean
inductive EvaluatesLoose (ρ : Env) : Expr → Result → Prop where
  | strict {e : Expr} {R : Result} : Evaluates ρ e R → EvaluatesLoose ρ e R
  | addRightError (l : Expr) {r : Expr} {d : EvalError} :
      EvaluatesLoose ρ r (.error d) → EvaluatesLoose ρ (.add l r) (.error d)

theorem loose_left :
    EvaluatesLoose ρA competing (.error (.shapeMismatch (2, 3) (3, 1))) :=
  .strict (.addLeftError rightSum
    (.addMismatch (.var "x") (.var "y") (fun h => by cases h.1)))

theorem loose_right :
    EvaluatesLoose ρA competing (.error (.shapeMismatch (3, 2) (3, 1))) :=
  .addRightError leftSum
    (.strict (.addMismatch (.transOk (.var "x")) (.var "y") (fun h => by cases h.2)))
```

Take `competing`, the expression $`(x+y)+(T(x)+y)` of §2.2, in $`ρ_A`. The left addition fails with $`\mathrm{mismatch}(2×3,3×1)`, and _L-err_ passes that error on. The right addition fails with $`\mathrm{mismatch}(3×2,3×1)`, and the new rule passes that one on. The expression now has two results, so the loose rules are not deterministic, and no evaluator can agree with them. The left premise of _R-err_ is what makes Corollary 3.4 (a) true.

## Right-first rules
%%%
tag := "right-first-rules"
%%%

The right-first evaluator `evalRight` of §2.6 has its own judgment, written $`ρ⊢e⇓'R`. Its rules change only the two error propagation rules of addition. The right error needs no left premise, and the left error needs a right success.

$$`\dfrac{ρ⊢r⇓'\mathrm{error}(d)}{ρ⊢l+r⇓'\mathrm{error}(d)}\;\textsf{R-err}'\qquad \dfrac{ρ⊢r⇓'\mathrm{ok}(b)\quad ρ⊢l⇓'\mathrm{error}(d)}{ρ⊢l+r⇓'\mathrm{error}(d)}\;\textsf{L-err}'`

The other six rules are those of Definition 3.1 with $`⇓'` in place of $`⇓`, so _A-dim_ still records the left shape first. In Lean, `EvaluatesRight` has the constructors of `Evaluates` with the two propagation rules replaced.

```lean
inductive EvaluatesRight (ρ : Env) : Expr → Result → Prop where
  | lit (m : Matrix) : EvaluatesRight ρ (.lit m) (.ok m)
  | var (x : String) : EvaluatesRight ρ (.var x) (.ok (ρ x))
  | transOk {e : Expr} {m : Matrix} :
      EvaluatesRight ρ e (.ok m) → EvaluatesRight ρ (.trans e) (.ok (transpose m))
  | transError {e : Expr} {d : EvalError} :
      EvaluatesRight ρ e (.error d) → EvaluatesRight ρ (.trans e) (.error d)
  | addRightError (l : Expr) {r : Expr} {d : EvalError} :
      EvaluatesRight ρ r (.error d) → EvaluatesRight ρ (.add l r) (.error d)
  | addLeftError {l r : Expr} {b : Matrix} {d : EvalError} :
      EvaluatesRight ρ r (.ok b) → EvaluatesRight ρ l (.error d) →
      EvaluatesRight ρ (.add l r) (.error d)
  | addOk {l r : Expr} {a b : Matrix} :
      EvaluatesRight ρ l (.ok a) → EvaluatesRight ρ r (.ok b) →
      (hr : a.rows = b.rows) → (hc : a.cols = b.cols) →
      EvaluatesRight ρ (.add l r) (.ok (sumMatrix a b hr hc))
  | addMismatch {l r : Expr} {a b : Matrix} :
      EvaluatesRight ρ l (.ok a) → EvaluatesRight ρ r (.ok b) →
      ¬ (a.rows = b.rows ∧ a.cols = b.cols) →
      EvaluatesRight ρ (.add l r) (.error (.shapeMismatch (shape a) (shape b)))
```

The right-first rules are deterministic too. One proof repeats Theorem 3.2 for `evalRight` with the two error cases changed. A direct proof needs no evaluator. It uses rule induction on the first derivation, with a hypothesis that holds for every second derivation of the same child. In each case, inversion of the second derivation leaves only the rules whose conclusion has the same form.

For example, let the first derivation end with _R-err_′ and the second with _A-ok_. The hypothesis for $`r` says that every derivation for $`r` has the result $`\mathrm{error}(d)`. But _A-ok_ has a premise that derives $`\mathrm{ok}(b)` for $`r`, so this pair of last rules cannot occur. Homework [C03-DET](chapter-03/index.html#C03-DET) asks for the whole proof in Lean. Chapters 4 and 7 keep the left-first rules of Definition 3.1 as their reference.

# Summary
%%%
tag := "ch03-summary"
number := false
%%%

The numbered definitions and theorems of this chapter:

:::table +header
*
  * Number
  * Statement
  * Lean name
*
  * Definition 3.1
  * First-error evaluation as eight rules
  * `Evaluates`
*
  * Theorem 3.2
  * A derivation of a result means that the evaluator computes that result.
  * `Evaluates.toEval`
*
  * Theorem 3.3
  * Every expression has a derivation of its computed result, so the rules and the evaluator agree.
  * `eval_has_derivation`, `evaluates_iff`
*
  * Corollary 3.4
  * Each expression has exactly one result in each environment.
  * `evaluates_deterministic`, `evaluates_total`
*
  * Lemma 3.5
  * A failing transpose has a child that fails with the same error.
  * `trans_error_inv`
:::

The Lean constructs used in this chapter, in the order of the sections:

:::table +header
*
  * Construct
  * What it does
*
  * `inductive P : … → Prop`
  * An inductive predicate: one constructor per rule, whose arguments are the premises.
*
  * `rw [h] at h'`
  * Rewrite the type of the hypothesis `h'` instead of the goal.
*
  * `induction h with`, `h` a derivation
  * Rule induction: one goal per rule, with a hypothesis for each premise.
*
  * `cases h : t with`
  * Split on the value of `t` and keep the equation `h` of each branch.
*
  * `⟨…, …⟩` for `↔` and `∃`; `.1`, `.2` for `∧`
  * Build an equivalence from two directions or existence from a witness; take a conjunction apart.
*
  * `h ▸ t`
  * Rewrite the type of `t` with the equation `h`.
*
  * `.symm`, `.trans`
  * Reverse an equation; chain two equations with the same middle term.
*
  * `cases h with`, `h` a derivation
  * Inversion: one case for each rule that can end `h`.
:::

::::proofExercise "Board exercise — Why dropping the left-success premise from R-err destroys determinism"
Suppose someone replaces rule _R-err_ with a simpler rule _R-err-bad_ that has only one premise, $`\rho \vdash r \Downarrow \mathrm{error}(d)`, and concludes $`\rho \vdash l + r \Downarrow \mathrm{error}(d)`. Exhibit one expression and environment from Chapter 2 that now admit *two distinct* derivations with *different* results, and pinpoint which case of Theorem 3.2 breaks.

1. Take `competing` $`= (x + y) + (T(x) + y)` in $`\rho_A` ($`x \mapsto A` of shape $`2\times 3`, $`y \mapsto D` of shape $`3\times 1`).
2. Using _L-err_ on the left child $`x + y`, we derive $`\rho_A \vdash \mathrm{competing} \Downarrow \mathrm{error}(\mathrm{mismatch}(2\times 3, 3\times 1))`.
3. Using _R-err-bad_ on the right child $`T(x) + y` (without checking that $`x + y` succeeded!), we *also* derive $`\rho_A \vdash \mathrm{competing} \Downarrow \mathrm{error}(\mathrm{mismatch}(3\times 2, 3\times 1))`.
4. Determinism (Corollary 3.4 (a)) fails directly, and in Theorem 3.2 the _R-err-bad_ branch gets stuck because `(eval ρ l).bind ...` does not reach `eval ρ r` when `eval ρ l` is `.error d₁`!
::::

# Further reading
%%%
tag := "ch03-further"
number := false
%%%

* The companion textbook _Programming Languages_, online edition, [Chapter 1, “Arithmetic Expressions”](https://maokami.github.io/programming-languages/chapter-01/index.html), §1.3 “Evaluation judgments” and §1.4 “Correspondence and determinacy” (read 2026-12-18). The judgment notation of this chapter, and the same correspondence in both directions for integer expressions.
* Anne Baanen, Alexander Bentkamp, Jasmin Blanchette, Xavier Généreux, Johannes Hölzl and Jannis Limperg, [_The Hitchhiker's Guide to Logical Verification_](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf), 2026 desktop edition, §6.3 “Rule Induction”, §6.5 “Elimination”, §9.3 “Big-Step Semantics” and §9.4 “Properties of the Big-Step Semantics”. Inductive predicates in Lean, and a big-step semantics whose determinism is proved directly by rule induction, as in C03-DET.
* Tobias Nipkow and Gerwin Klein, [_Concrete Semantics with Isabelle/HOL_](https://concrete-semantics.org/), Springer, 2014, §7.2 “Big-Step Semantics”, in particular §7.2.3 “Rule Inversion” and §7.2.5 “Execution in IMP is Deterministic”. The same methods for an imperative language, in another proof assistant.

# Exercises
%%%
tag := "ch03-exercises"
number := false
%%%

Each problem has a paper part and a Lean part, and you copy and check starter files as in the [Chapter 1 Exercises](chapter-01/index.html#ch01-exercises). In each derivation, tell apart the rule where an error is created and the rules that only pass it on.

## C03-TRACE · Reading another failing derivation ★
%%%
tag := "C03-TRACE"
%%%

`practiceTree` is $`T(x+y)`. The successful environment gives `A` to both names. First write down the entries and the shape of the inner sum, then write the list of entries after the transpose in `traceOkAnswer`. The failing environment gives `D` to $`x` and `A` to $`y`. Starting from the two leaves, draw the derivation tree of `trace_failure`. Then mark in that derivation the horizontal line where the error arises and the one where the error is passed on.

In Lean, fill in `traceOkAnswer` and prove `trace_ok` and `trace_failure`.

```
cp -n exercises/03/C03-TRACE.lean MyC03Trace.lean
python3 check_exercise.py C03-TRACE MyC03Trace.lean
```

Hint: write the derivation from the bottom up. Which constructor concludes the failure of a transpose, and which addition rule supplies its premise? `example_error` in §3.3 has the same form.

[Solution ↓](chapter-03/index.html#sol-C03-TRACE)

## C03-RULE · Naming the rules of a failure ★
%%%
tag := "C03-RULE"
%%%

Put the failing $`E` on either side of an outer addition. `leftFail` is $`E+⟨A⟩` and `rightFail` is $`⟨A⟩+E`.

```lean
def leftFail : Expr := .add bigE (.lit A)
def rightFail : Expr := .add (.lit A) bigE
```

On paper, write the derivation of each expression in $`ρ_D`, with the name of a rule beside every horizontal line. Mark the line where the error is created, and say which judgment one tree needs that the other does not. In Lean, prove `left_fail` and `right_fail`, which give both expressions the error `dDB`.

```
cp -n exercises/03/C03-RULE.lean MyC03Rule.lean
python3 check_exercise.py C03-RULE MyC03Rule.lean
```

Hint: both trees reuse the derivation `example_error` of §3.3. `addLeftError` takes the right expression as an explicit argument, and `addRightError` takes a derivation for the left side.

[Solution ↓](chapter-03/index.html#sol-C03-RULE)

# Homework
%%%
tag := "ch03-homework"
number := false
%%%

C03-BRANCH and C03-ZERO use `SExpr` and `seval` from the [Chapter 2 Homework](chapter-02/index.html#ch02-homework) and the rules `SEvaluates` below. Besides the eight rules of Definition 3.1, `SEvaluates` has two new rules for the scalar multiple `scale`.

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

## C03-BRANCH · Adding cases to Theorems 3.2 and 3.3 ★★
%%%
tag := "C03-BRANCH"
%%%

First write the rules in two lines. Separate the case where the child succeeds from the case where it fails, write the inference rules on paper, and below them write one computation step with `do`. Then compare with `scaleOk`, `scaleError` and `seval_scale`. Check whether the child's derivation is still required when the factor is 0.

The earlier cases of both directions are given. In the forward direction, write down for each new rule the induction hypothesis obtained from the premise derivation, then compute `seval_scale` with that equation. In the backward direction, split into two cases according to the computed result of the child and adapt the child's induction hypothesis to each branch. In Lean, fill in the three `sorry`.

```
cp -n exercises/03/C03-BRANCH.lean MyC03Branch.lean
python3 check_exercise.py C03-BRANCH MyC03Branch.lean
```

Hint: a scalar multiple also takes one child and changes only a successful matrix. Start from the transpose case, and replace `seval_trans` with `seval_scale` and the transpose rules with the scalar rules, which take the factor `a` as an explicit argument.

[Solution ↓](chapter-03/index.html#sol-C03-BRANCH)

## C03-ZERO · Before multiplying by 0 ★★
%%%
tag := "C03-ZERO"
%%%

$`0·(x+⟨B⟩)` produces the 2×3 zero matrix in $`ρ_A`. Consider a candidate change that makes it return the same 2×3 zero matrix in every environment. Explain, naming the rules, why $`ρ_D` refutes that candidate.

In Lean, prove in turn the success in $`ρ_A` and its entries, the failing derivation in $`ρ_D`, and that the result differs from the constant zero matrix.

```
cp -n exercises/03/C03-ZERO.lean MyC03Zero.lean
python3 check_exercise.py C03-ZERO MyC03Zero.lean
```

Hint: the last rule of `zero_error` does not look at the factor. Build the derivation of the child addition as `sum_error` in §3.3 does. In `zero_const_differs`, take the assumption that the two results are equal and split it with `cases`.

[Solution ↓](chapter-03/index.html#sol-C03-ZERO)

## C03-DET · Right-first rules are deterministic ★★★
%%%
tag := "C03-DET"
%%%

Prove the determinism of the right-first rules `EvaluatesRight` of §3.7.2 without an evaluator, by rule induction.

On paper, list the pairs of last rules that can end two derivations of the same addition. For each pair, say which induction hypothesis makes the two results equal, or shows that the pair cannot occur. In Lean, prove `evaluatesRight_deterministic`.

```
cp -n exercises/03/C03-DET.lean MyC03Det.lean
python3 check_exercise.py C03-DET MyC03Det.lean
```

Hint: begin with `induction h₁ generalizing R₂ with`, so that each induction hypothesis holds for every second result. In each case take `h₂` apart with `cases`. When a hypothesis gives an equation between two `.ok`, or between `.ok` and `.error`, `cases` on that equation substitutes the matrices or closes the goal.

[Solution ↓](chapter-03/index.html#sol-C03-DET)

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

## C03-RULE
%%%
tag := "sol-C03-RULE"
%%%

In both trees the error is created by _A-dim_ inside $`E`, and the two _T-err_ above it pass it on. The outer rule passes it on once more. `leftFail` ends with _L-err_, whose only premise is the derivation of $`E`; the literal on the right is never evaluated. `rightFail` ends with _R-err_, which also needs the _Lit_ judgment for the literal on the left. With $`d` the error of §3.2 and the tree of §3.2 above $`E`:

$$`\dfrac{ρ_D⊢E⇓\mathrm{error}(d)}{ρ_D⊢E+⟨A⟩⇓\mathrm{error}(d)}\;\textsf{L-err}\qquad \dfrac{\dfrac{}{ρ_D⊢⟨A⟩⇓\mathrm{ok}(A)}\;\textsf{Lit}\quad ρ_D⊢E⇓\mathrm{error}(d)}{ρ_D⊢⟨A⟩+E⇓\mathrm{error}(d)}\;\textsf{R-err}`

```lean -keep
theorem left_fail : Evaluates ρD leftFail (.error dDB) :=
  .addLeftError (.lit A) example_error

theorem right_fail : Evaluates ρD rightFail (.error dDB) :=
  .addRightError (.lit A) example_error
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

## C03-DET
%%%
tag := "sol-C03-DET"
%%%

Rule induction on `h₁`, with `R₂` generalized, gives for each premise a hypothesis that holds for every derivation of the same child. A literal and a variable each have one rule. For a transpose, both derivations end with a transpose rule, and the hypothesis for the child decides between success and failure and makes the matrices equal. For an addition, four rules can end each derivation. When both end with the same rule, the hypotheses make the results of the premises equal. A pair whose premises give the same child a success and an error cannot occur. The pair _A-ok_ and _A-dim_ leaves equal matrices with contradictory shape conditions.

```lean -keep
theorem evaluatesRight_deterministic {ρ : Env} {e : Expr} {R₁ R₂ : Result}
    (h₁ : EvaluatesRight ρ e R₁) (h₂ : EvaluatesRight ρ e R₂) : R₁ = R₂ := by
  induction h₁ generalizing R₂ with
  | lit m => cases h₂; rfl
  | var x => cases h₂; rfl
  | transOk _ ih =>
    cases h₂ with
    | transOk h => cases ih h; rfl
    | transError h => cases ih h
  | transError _ ih =>
    cases h₂ with
    | transOk h => cases ih h
    | transError h => exact ih h
  | addRightError _ _ ih =>
    cases h₂ with
    | addRightError _ hr => exact ih hr
    | addLeftError hr _ => cases ih hr
    | addOk _ hr _ _ => cases ih hr
    | addMismatch _ hr _ => cases ih hr
  | addLeftError _ _ ihR ihL =>
    cases h₂ with
    | addRightError _ hr => cases ihR hr
    | addLeftError _ hl => exact ihL hl
    | addOk hl _ _ _ => cases ihL hl
    | addMismatch hl _ _ => cases ihL hl
  | addOk _ _ hr hc ihL ihR =>
    cases h₂ with
    | addRightError _ hr' => cases ihR hr'
    | addLeftError _ hl' => cases ihL hl'
    | addOk hl' hr' _ _ => cases ihL hl'; cases ihR hr'; rfl
    | addMismatch hl' hr' hne => cases ihL hl'; cases ihR hr'; exact absurd ⟨hr, hc⟩ hne
  | addMismatch _ _ hne ihL ihR =>
    cases h₂ with
    | addRightError _ hr' => cases ihR hr'
    | addLeftError _ hl' => cases ihL hl'
    | addOk hl' hr' hr hc => cases ihL hl'; cases ihR hr'; exact absurd ⟨hr, hc⟩ hne
    | addMismatch hl' hr' _ => cases ihL hl'; cases ihR hr'; rfl
```


```lean -show
end Chapter03
```
