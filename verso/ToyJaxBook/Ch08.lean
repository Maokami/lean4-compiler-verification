import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Ch07

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Shape Checking and Safety" =>
%%%
tag := "ch08"
file := "chapter-08"
%%%

:::chapterGuide
*In this chapter.* Compute the shape of an expression from the shapes of its inputs, once as a function and once as four rules. Prove that an expression that passes this check evaluates without error to a matrix of that shape, and that optimization and code generation keep the guarantee.

*Prerequisites.* Chapters 2, 3, 5 and 7.

*Next.* [Chapter 9](chapter-09/index.html) follows the machine as it executes one instruction at a time and relates its final state to the result of the interpreter.
:::

*Lean 4* · [The Lean file of this chapter](lean/Ch08.html) · [All Lean sources](lean/index.html) · Module `Chapter08` · 6 exercises & homework (`C08-INFER`–`C08-SCALE`)

:::keyTerms
Term :: Symbol / Lean :: Meaning :: First use
Shape environment :: $`Γ`, `ShapeEnv` :: Function `String → Shape` assigning expected `(rows, cols)` dimensions to input names :: §8.1
Shape inference :: `shapeOf Γ e` :: Recursive checker returning `some s` or `none` without reading matrix entries :: §8.1
Shape judgment :: $`Γ ⊢ e : s`, `HasShape` :: Four-rule inductive predicate deriving static shape $`s` in $`Γ` :: §8.2
Fitting environment :: `Fits Γ ρ` :: Bridge predicate `∀ x, shape (ρ x) = Γ x` connecting static shapes to runtime matrices :: §8.2
Safety :: `safety`, `compiled_safe` :: Theorem that a checked expression evaluates and executes without any error :: §8.4, §8.6
:::

Before JAX compiles a function, it traces the function on abstract values that record only the shape and the element type of each array. The trace computes the shape of every intermediate array, and an operation on arrays of incompatible shapes fails during the trace, before any number is read. The evaluator of Chapter 2 finds the same failure only while it runs, after it has read the input matrices.

*Can we tell from the shapes of the inputs alone that an expression evaluates without error?*

If the evaluator of Chapter 2 is an idealized interpreter, the check of this chapter is an idealized type checker: it computes with shapes where the evaluator computes with matrices. We define the check as a function (Definition 8.1) and as four rules (Definition 8.2), and prove that the two agree (Theorem 8.4). The main result is *safety* (Theorem 8.6). In an environment whose matrices have the expected shapes, an expression that passes the check evaluates without error to a matrix of the inferred shape. The converse also holds (Theorem 8.7). The optimizer keeps shapes (Theorem 8.9), so the code generated for a checked expression runs without error (Corollary 8.10).

:::figureDiagram "ch08-static-shape-safety"
How compile-time shape checking (`shapeOf` / `HasShape`) and `Fits Γ ρ` rule out runtime `EvalError` and `VMError` across `opt` and `compile`.
:::

:::table +header
*
  * Aspect
  * Dynamic runtime check (`eval`, Ch 2)
  * Static shape check (`shapeOf` / `HasShape`, Ch 8)
*
  * Input data required
  * Full runtime `Env` holding every matrix entry
  * Only `ShapeEnv` mapping names to `(rows, cols)` pairs
*
  * When mismatch is caught
  * During execution, after earlier matrix operations have already run
  * At compile time, before reading a single matrix entry
*
  * Failure payload
  * Ordered first error `Except.error (.shapeMismatch p q)`
  * `Option.none` (absence of a `HasShape` derivation; order-independent!)
*
  * Downstream guarantee
  * Reports what happened on *one* environment `ρ`
  * `compiled_safe`: guarantees `ok (m :: st)` across *every* `ρ` satisfying `Fits Γ ρ`
:::

The chapter uses the following results.

:::table +header
*
  * Number
  * Statement
  * Lean name
*
  * Definition 1.1
  * A matrix $`m` of shape $`r×c` has the transpose $`τ(m)` of shape $`c×r`.
  * `shape`, `transpose`
*
  * Definitions 2.1, 2.2 and 2.4, Lemma 2.3
  * An addition succeeds exactly when its two shapes are equal, and otherwise fails with $`\mathrm{mismatch}(p,q)`, the left shape first. `eval ρ e` is $`\mathrm{ok}(m)` or the first error, and an addition evaluates its left operand first.
  * `addMatrices`, `addMatrices_ok`, `addMatrices_mismatch`, `eval`
*
  * §2.6.2
  * In the expression `competing`, the two children of the outer addition fail with different errors.
  * `competing`
*
  * Definition 3.1, Theorems 3.2 and 3.3, Corollary 3.4, Lemma 3.5
  * The evaluation rules and `eval` agree, by rule induction in one direction and structural induction in the other. Hence a result is unique. Inversion reads the premises of a rule back from its conclusion.
  * `Evaluates`, `evaluates_iff`, `evaluates_deterministic`, `trans_error_inv`
*
  * Definition 5.1 and Theorem 5.3
  * $`\mathrm{opt}` rebuilds an expression from the leaves up, and at each transpose `cancelPair` removes a transpose that the child already has. It keeps every value and first error.
  * `opt`, `cancelPair`, `opt_equiv`
*
  * Theorem 7.2 and Corollary 7.3
  * On every initial stack $`s`, the generated code $`G(e)` gives $`\mathrm{ok}(m::s)` when $`e` gives $`\mathrm{ok}(m)`, and $`\mathrm{error}(\mathrm{eval}(d))` when $`e` gives $`\mathrm{error}(d)`. It never underflows the stack.
  * `compile_stack`, `compile_no_underflow`
:::

```lean -show
namespace Chapter08

open Chapter01 (Matrix shape transpose scaleMatrix)
open Chapter02 (Expr Env EvalError eval evalRight sumMatrix addMatrices addMatrices_ok
  addMatrices_mismatch eval_trans eval_add competing SExpr seval seval_scale)
open Chapter04 (A B D ρA ρD sumExpr bigE)
open Chapter05 (opt cancelPair)
open Chapter06 (Stack run)
open Chapter07 (compile compile_stack nested)
```

# Knowing shapes before running
%%%
tag := "shapes-before-running"
%%%

Chapter 1 noted that a name has no shape of its own until an environment fixes its matrix. A check that runs before the inputs exist must take the shapes from somewhere else. A *shape environment* $`Γ` gives a shape to every name. We use two of them. $`Γ_A` gives 2×3 to $`x` and 3×1 to every other name, the shapes of $`ρ_A`. $`Γ_D` gives 3×1 to every name, the shapes of $`ρ_D`.

The examples use the matrices of the earlier chapters: $`A` and $`B` are 2×3, $`D` is 3×1, $`ρ_A` gives $`A` to $`x`, $`ρ_D` gives $`D` to $`x`, and both give $`D` to every other name.

To find the shape of $`E=T(T(x+⟨B⟩))` in $`Γ_A`, start at the leaves. The name $`x` has the shape $`Γ_A(x)=2×3`, and the literal $`⟨B⟩` has the shape of $`B`, also 2×3. The two shapes of the addition are equal, so $`x+⟨B⟩` has the shape 2×3, as a sum of Definition 2.1 does. A transpose swaps the two numbers, so $`T(x+⟨B⟩)` has the shape 3×2, and $`E` has 2×3 again.

In $`Γ_D` the name $`x` has the shape 3×1, and $`⟨B⟩` still has 2×3. The two shapes of the addition differ, so the addition has no shape, and neither do the two transposes above it. The table lists every subexpression of $`E`.

:::table +header
*
  * Subexpression
  * Shape in $`Γ_A`
  * Shape in $`Γ_D`
*
  * $`x`
  * 2×3
  * 3×1
*
  * $`⟨B⟩`
  * 2×3
  * 2×3
*
  * $`x+⟨B⟩`
  * 2×3
  * none, since 3×1 ≠ 2×3
*
  * $`T(x+⟨B⟩)`
  * 3×2
  * none
*
  * $`E`
  * 2×3
  * none
:::

No step of this computation read an entry of a matrix, yet both columns agree with the runs of Chapter 2. In $`ρ_A`, $`E` evaluates to $`S=A+B`, a 2×3 matrix. In $`ρ_D` it fails at the same addition, with $`\mathrm{mismatch}(3×1,\,2×3)`. The column of $`Γ_D` records only that the check failed, not which shapes clashed; §8.7.1 returns to that difference.

*Definition 8.1 (Shape inference).* A shape is a pair $`(r,c)` of natural numbers, and $`\mathrm{swap}(r,c)=(c,r)`. A shape environment $`Γ` gives a shape to every name. The *shape inference* $`\mathrm{shapeOf}\ Γ\ e` is either $`\mathrm{some}(s)` for a shape $`s` or $`\mathrm{none}`, defined by recursion on $`e`.

$$`\mathrm{shapeOf}\ Γ\ ⟨m⟩=\mathrm{some}(\mathrm{shape}(m)),\qquad \mathrm{shapeOf}\ Γ\ x=\mathrm{some}(Γ(x))`

For a transpose, if $`\mathrm{shapeOf}\ Γ\ e=\mathrm{some}(s)` then $`\mathrm{shapeOf}\ Γ\ (T(e))=\mathrm{some}(\mathrm{swap}(s))`, and if $`\mathrm{shapeOf}\ Γ\ e=\mathrm{none}` then so is the result.

For an addition, if $`\mathrm{shapeOf}\ Γ\ l=\mathrm{some}(p)` and $`\mathrm{shapeOf}\ Γ\ r=\mathrm{some}(q)` with $`p=q`, the result is $`\mathrm{some}(p)`. In every other case it is $`\mathrm{none}`.

The definition follows Definition 2.4 clause by clause, with shapes in place of matrices, $`\mathrm{swap}` in place of $`τ` and $`\mathrm{none}` in place of an error. `eval` compares the shapes of two matrices that it has computed, while $`\mathrm{shapeOf}` compares two shapes that it has inferred. One difference matters later. $`\mathrm{none}` carries no information, so it does not matter which child of an addition the check looks at first.

In Lean, a result that may be missing has the type `Option Shape`, whose values are `some s` and `none`. `Shape` abbreviates `Nat × Nat`, the pair type that Chapter 0 also called `Shape`, and the library function `Prod.swap` swaps the two components of a pair.

```lean (name := shapeOf)
abbrev Shape := Nat × Nat

abbrev ShapeEnv := String → Shape

def shapeOf (Γ : ShapeEnv) : Expr → Option Shape
  | .lit m => some (shape m)
  | .var x => some (Γ x)
  | .trans e => (shapeOf Γ e).map Prod.swap
  | .add l r =>
    match shapeOf Γ l, shapeOf Γ r with
    | some p, some q => if p = q then some p else none
    | _, _ => none
```

`Option.map f` applies `f` inside `some` and leaves `none` alone, so the clause for a transpose fits on one line. The clause for an addition matches two values at once. The pattern `some p, some q` requires both children to have a shape, and the pattern `_, _` catches the three remaining combinations, in each of which some child gives `none`. The condition `p = q` compares two pairs of numbers, and Lean decides it by computation.

The two shape environments are built as the environments of matrices are: `shapes p q` gives `p` to `x` and `q` to every other name. `rfl` then checks three cells of the table by computation, and `#eval` prints three more results.

```lean (name := shapeEnvs)
def shapes (p q : Shape) : ShapeEnv :=
  fun name => if name == "x" then p else q

def ΓA : ShapeEnv := shapes (2, 3) (3, 1)

def ΓD : ShapeEnv := shapes (3, 1) (3, 1)

example : shapeOf ΓA sumExpr = some (2, 3) := rfl

example : shapeOf ΓA bigE = some (2, 3) := rfl

example : shapeOf ΓD bigE = none := rfl
```

```lean (name := shapeEval)
#eval [shapeOf ΓA (.trans sumExpr), shapeOf ΓD (.trans (.var "x")), shapeOf ΓD sumExpr]
```

```leanOutput shapeEval
[some (3, 2), some (1, 3), none]
```

The first and the last result are cells of the table. The middle one is not: in $`Γ_D` the expression $`T(x)` has the shape 1×3, because the failure of $`E` lies in the addition, not in $`x`.

# Four shape rules
%%%
tag := "shape-rules"
%%%

Chapter 3 described evaluation by rules as well as by a function, and we do the same for shapes. The *shape judgment* $`Γ⊢e:s` reads “in $`Γ`, the expression $`e` has the shape $`s`”.

*Definition 8.2 (Shape judgment).* $`Γ⊢e:s` holds when finitely many uses of the following four rules derive it.

$$`\dfrac{}{Γ⊢⟨m⟩:\mathrm{shape}(m)}\;\textsf{Lit}\qquad \dfrac{}{Γ⊢x:Γ(x)}\;\textsf{Var}\qquad \dfrac{Γ⊢e:s}{Γ⊢T(e):\mathrm{swap}(s)}\;\textsf{T}\qquad \dfrac{Γ⊢l:s\quad Γ⊢r:s}{Γ⊢l+r:s}\;\textsf{Add}`

Rule Add reads in two steps: (1) if $`l` has the shape $`s` and (2) $`r` has the same shape $`s`, then $`l+r` has the shape $`s`. The one letter $`s` in both premises is the shape check of Definition 2.1. The eight rules of Definition 3.1 included a rule that produces an error, but no rule here applies to an addition of two different shapes. A failed check is the absence of a derivation, not a judgment of its own.

The derivation of $`E` in $`Γ_A` repeats the computation of §8.1. Var and Lit give the two leaves the shape 2×3, Add applies because the two shapes are the same, and each T swaps.

$$`\dfrac{\dfrac{\dfrac{\dfrac{}{Γ_A⊢x:2×3}\;\textsf{Var}\quad \dfrac{}{Γ_A⊢⟨B⟩:2×3}\;\textsf{Lit}}{Γ_A⊢x+⟨B⟩:2×3}\;\textsf{Add}}{Γ_A⊢T(x+⟨B⟩):3×2}\;\textsf{T}}{Γ_A⊢E:2×3}\;\textsf{T}`

In $`Γ_D` no derivation ends in $`Γ_D⊢x+⟨B⟩:s`, for any $`s`. Only Add can end it, and its premises would be $`Γ_D⊢x:s` and $`Γ_D⊢⟨B⟩:s`. Only Var derives the first, so $`s` would be 3×1. Only Lit derives the second, so $`s` would be 2×3. This is inversion, as in Lemma 3.5: the form of a judgment tells which rule can end its derivation.

In Lean the judgment is an inductive predicate with one constructor for each rule. The shape environment is a parameter, and the expression and the shape are indices.

```lean (name := HasShape)
inductive HasShape (Γ : ShapeEnv) : Expr → Shape → Prop where
  | lit (m : Matrix) : HasShape Γ (.lit m) (shape m)
  | var (x : String) : HasShape Γ (.var x) (Γ x)
  | trans {e : Expr} {s : Shape} : HasShape Γ e s → HasShape Γ (.trans e) s.swap
  | add {l r : Expr} {s : Shape} :
      HasShape Γ l s → HasShape Γ r s → HasShape Γ (.add l r) s
```

`s.swap` is `Prod.swap s`. `Shape` is an `abbrev`, so Lean looks through it to `Nat × Nat` and finds the library function. If we defined a function `Shape.swap` of our own, the same notation would pick that one instead. A proof would then meet two functions for one operation, our rules using one and library lemmas such as `Prod.swap_swap` the other.

The derivation of $`E` becomes a term built from the constructors, written from the root of the tree towards the leaves. Lean fills in the shapes. To accept `.add`, it must also compute that `ΓA "x"` and `shape B` are the same pair.

```lean (name := bigE_shape)
theorem bigE_shape : HasShape ΓA bigE (2, 3) :=
  .trans (.trans (.add (.var "x") (.lit B)))
```

`cases` performs the inversion in $`Γ_D`. Only `add` concludes a judgment about an addition, so `cases h` leaves one case with the premises `hl` and `hr`. `cases hl` finds that only `var` concludes a judgment about a name, and sets the shape to `ΓD "x"`. `cases hr` would have to set the same shape to `shape B`. Lean computes the two pairs, 3×1 and 2×3, and closes the case because no constructor applies.

```lean (name := sum_no_shape)
example (s : Shape) : ¬ HasShape ΓD sumExpr s := by
  intro h
  cases h with
  | add hl hr =>
    cases hl
    cases hr
```

A judgment speaks about shapes, but a run uses matrices. $`Γ_A⊢E:2×3` cannot promise anything about $`ρ_D`, whose $`x` is 3×1. A judgment in $`Γ` can only speak about environments whose matrices have the shapes that $`Γ` gives.

*Definition 8.3 (Fitting environment).* An environment $`ρ` *fits* a shape environment $`Γ` when $`\mathrm{shape}(ρ(x))=Γ(x)` for every name $`x`.

$`ρ_A` fits $`Γ_A`, and $`ρ_D` fits $`Γ_D`. $`ρ_D` does not fit $`Γ_A`, because $`ρ_D(x)=D` is 3×1. In Lean, `Fits` is a proposition about all names. Its proof for $`ρ_A` uses `change`, introduced in Chapter 5 (§5.2) and used again in Chapter 7 (§7.3), to unfold both sides to their `if` expressions. Then `cases x == "x"` splits on the Boolean test, and in each branch both sides compute to the same pair.

```lean (name := Fits)
def Fits (Γ : ShapeEnv) (ρ : Env) : Prop := ∀ x, shape (ρ x) = Γ x

theorem fitsA : Fits ΓA ρA := by
  intro x
  change shape (if x == "x" then A else D) = (if x == "x" then (2, 3) else (3, 1))
  cases x == "x" <;> rfl
```

# Rules and inference agree
%%%
tag := "rules-and-inference"
%%%

We now have two descriptions of the check, as Chapter 3 had two descriptions of evaluation. The proof that they agree has the structure of Theorems 3.2 and 3.3.

*Theorem 8.4 (Rules and inference agree).* For every shape environment $`Γ`, expression $`e` and shape $`s`, $`Γ⊢e:s` holds if and only if $`\mathrm{shapeOf}\ Γ\ e=\mathrm{some}(s)`.

_Proof._ (⇒) By rule induction on the derivation, as in Theorem 3.2. For Lit and Var the function gives $`\mathrm{some}(\mathrm{shape}(m))` and $`\mathrm{some}(Γ(x))`. For T the induction hypothesis gives $`\mathrm{some}(s)` for the child, and the transpose clause gives $`\mathrm{some}(\mathrm{swap}(s))`. For Add the induction hypotheses give $`\mathrm{some}(s)` for both children, the test $`s=s` succeeds, and the result is $`\mathrm{some}(s)`.

(⇐) By structural induction on $`e`, for every $`s`, as in Theorem 3.3. A leaf gives $`\mathrm{some}` of its own shape, so $`s` is that shape, and Lit or Var applies. For $`T(c)`, the function cannot give $`\mathrm{none}` for $`c`, since then $`T(c)` would give $`\mathrm{none}` too. So $`c` gives $`\mathrm{some}(p)` with $`s=\mathrm{swap}(p)`, and the induction hypothesis with rule T gives the derivation. For $`l+r`, the children must give $`\mathrm{some}(p)` and $`\mathrm{some}(q)` with $`p=q`, and then $`s=p`. In every other case the function gives $`\mathrm{none}`. The induction hypotheses and rule Add give the derivation. □

The second direction needs its induction hypothesis for every shape, because the child of $`T(c)` has the shape $`p`, not $`s`. In Lean this is `generalizing s`, introduced in Chapter 6 (§6.5) and used in Chapter 7's `compile_stack` to generalize the initial stack.

```lean (name := hasShape_iff)
theorem hasShape_iff {Γ : ShapeEnv} {e : Expr} {s : Shape} :
    HasShape Γ e s ↔ shapeOf Γ e = some s := by
  constructor
  · intro h
    induction h with
    | lit m => rfl
    | var x => rfl
    | trans _ ih => simp only [shapeOf, ih, Option.map_some]
    | add _ _ ihl ihr => simp only [shapeOf, ihl, ihr, ↓reduceIte]
  · intro h
    induction e generalizing s with
    | lit m =>
      cases h
      exact .lit m
    | var x =>
      cases h
      exact .var x
    | trans c ih =>
      cases hc : shapeOf Γ c with
      | none => simp only [shapeOf, hc, Option.map_none] at h; cases h
      | some p =>
        simp only [shapeOf, hc, Option.map_some, Option.some.injEq] at h
        subst h
        exact .trans (ih hc)
    | add l r ihl ihr =>
      cases hl : shapeOf Γ l with
      | none => simp only [shapeOf, hl] at h; cases h
      | some p =>
        cases hr : shapeOf Γ r with
        | none => simp only [shapeOf, hl, hr] at h; cases h
        | some q =>
          by_cases hpq : p = q
          · simp only [shapeOf, hl, hr, hpq, ↓reduceIte, Option.some.injEq] at h
            subst hpq h
            exact .add (ihl hl) (ihr hr)
          · simp only [shapeOf, hl, hr, hpq, ↓reduceIte] at h
            cases h
```

`constructor` splits `↔` into two implications, as in Chapter 0. In the first, `simp only` rewrites the function with the induction hypotheses. `↓reduceIte`, the `if` counterpart of the `↓reduceDIte` that Chapter 7 used, picks a branch of an `if` once `simp` has reduced its condition, here `s = s`. In the second, each result of a child is a branch of `cases … with`. In the branches where `h` equates `none` with `some s`, `cases h` closes the goal, because no constructor makes the two equal. In the branch where both children have a shape, `subst` replaces `q` and `s` by `p`.

*Corollary 8.5 (Uniqueness of shapes).* If $`Γ⊢e:s_1` and $`Γ⊢e:s_2`, then $`s_1=s_2`.

_Proof._ By Theorem 8.4, $`\mathrm{some}(s_1)=\mathrm{shapeOf}\ Γ\ e=\mathrm{some}(s_2)`, and $`\mathrm{some}` is injective. □

This is the argument of Corollary 3.4 for results: a judgment that agrees with a function inherits its uniqueness. In Lean, `rw [hasShape_iff] at h₁ h₂` turns both judgments into equations, and `Option.some.inj` removes the `some`.

```lean (name := hasShape_unique)
theorem hasShape_unique {Γ : ShapeEnv} {e : Expr} {s₁ s₂ : Shape}
    (h₁ : HasShape Γ e s₁) (h₂ : HasShape Γ e s₂) : s₁ = s₂ := by
  rw [hasShape_iff] at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂
```

# Safety: a checked expression does not fail
%%%
tag := "safety"
%%%

Now the judgment meets evaluation. If $`Γ_A⊢E:2×3` is to mean anything for $`ρ_A`, evaluating $`E` in $`ρ_A` must succeed with a 2×3 matrix. Safety says this for every expression and every fitting environment.

:::annotatedFormula
$`\mathrm{Fits}\ \Gamma\ \rho \;\land\; (\Gamma \vdash e : s) \;\Longrightarrow\; \exists m,\; \mathrm{eval}\ \rho\ e = \mathrm{ok}(m) \;\land\; \mathrm{shape}(m) = s`

*Environment fit (`Fits Γ ρ`)*: invoked solely at variable leaves (`.var x`) to equate `shape (ρ x)` with `Γ x`.

*Strengthened witness (`eval ρ e = .ok m ∧ shape m = s`)*: coupling `.ok m` with `shape m = s` inside the existential conclusion is what supplies `a.rows = b.rows` and `a.cols = b.cols` to `addMatrices_ok` in the `.add` branch!
:::

*Proof strategy.* Prove `safety` by *rule induction* on the shape derivation `h : HasShape Γ e s` (`induction h with`). Because `HasShape` has no error rules, only four positive constructors appear (`lit`, `var`, `trans`, `add`). Keeping `shape m = s` coupled inside the existential induction hypotheses `ihl` and `ihr` lets the `add` branch chain `hsa : shape a = s` and `hsb : shape b = s` into `shape a = shape b`, project both components with `congrArg Prod.fst` and `congrArg Prod.snd`, and close with `addMatrices_ok`.

*Theorem 8.6 (Safety).* If $`ρ` fits $`Γ` and $`Γ⊢e:s`, then $`\mathrm{eval}\ ρ\ e=\mathrm{ok}(m)` for some matrix $`m` with $`\mathrm{shape}(m)=s`.

The conclusion names no particular matrix, because the check never sees an entry. It also says more than success: the matrix has the inferred shape. The proof needs that extra part, as the case Add will show.

_Proof._ By rule induction on $`Γ⊢e:s`.

_Case Lit._ $`\mathrm{eval}\ ρ\ ⟨m⟩=\mathrm{ok}(m)`, and $`m` has the shape $`\mathrm{shape}(m)`.

_Case Var._ $`\mathrm{eval}\ ρ\ x=\mathrm{ok}(ρ(x))`, and $`\mathrm{shape}(ρ(x))=Γ(x)` because $`ρ` fits $`Γ`. This is the only use of the fit.

_Case T._ The induction hypothesis gives $`m` with $`\mathrm{eval}\ ρ\ e=\mathrm{ok}(m)` and $`\mathrm{shape}(m)=s`. Then $`\mathrm{eval}\ ρ\ (T(e))=\mathrm{ok}(τ(m))`, and by Definition 1.1 the shape of $`τ(m)` is $`\mathrm{swap}(s)`.

_Case Add._ The induction hypotheses give $`a` and $`b` with $`\mathrm{eval}\ ρ\ l=\mathrm{ok}(a)`, $`\mathrm{eval}\ ρ\ r=\mathrm{ok}(b)` and $`\mathrm{shape}(a)=s=\mathrm{shape}(b)`. Equal shapes mean equal rows and equal columns, so by Lemma 2.3 the addition gives $`\mathrm{ok}` of the sum. The sum has the shape of $`a`, which is $`s`. □

Without $`\mathrm{shape}(m)=s` in the conclusion, the induction hypotheses of the case Add would say only that $`l` and $`r` succeed. Nothing would say that their values can be added, and the case could not be finished. A stronger statement makes the induction go through, as the arbitrary initial stack did in Chapter 7.

```lean (name := safety)
theorem safety {Γ : ShapeEnv} {ρ : Env} {e : Expr} {s : Shape}
    (hfit : Fits Γ ρ) (h : HasShape Γ e s) :
    ∃ m, eval ρ e = .ok m ∧ shape m = s := by
  induction h with
  | lit m => exact ⟨m, rfl, rfl⟩
  | var x => exact ⟨ρ x, rfl, hfit x⟩
  | trans _ ih =>
    obtain ⟨m, hm, hs⟩ := ih
    refine ⟨transpose m, ?_, ?_⟩
    · rw [eval_trans, hm]
      rfl
    · rw [← hs]
      rfl
  | add _ _ ihl ihr =>
    obtain ⟨a, ha, hsa⟩ := ihl
    obtain ⟨b, hb, hsb⟩ := ihr
    have hab : shape a = shape b := hsa.trans hsb.symm
    have hr : a.rows = b.rows := congrArg Prod.fst hab
    have hc : a.cols = b.cols := congrArg Prod.snd hab
    refine ⟨sumMatrix a b hr hc, ?_, hsa⟩
    rw [eval_add, ha, hb]
    exact addMatrices_ok a b hr hc
```

The conclusion is an existential statement with a conjunction inside. `⟨m, rfl, rfl⟩` proves it by naming the witness and both proofs, and `obtain` takes a hypothesis of that form apart (Chapter 0). `refine ⟨w, ?_, ?_⟩` gives the witness `w` at once and leaves each `?_` as a new goal. The table follows the case `add`. The pattern `add _ _ ihl ihr` names neither the two operands nor their shape, so Lean shows them as `l✝`, `r✝` and `s✝`; the table writes `l`, `r` and `s`.

:::table +header
*
  * Tactic
  * Goal afterwards
*
  * (start of the case)
  * `⊢ ∃ m, eval ρ (l.add r) = .ok m ∧ shape m = s`, with existential statements `ihl` and `ihr` about `l` and `r`.
*
  * `obtain ⟨a, ha, hsa⟩ := ihl`, `obtain ⟨b, hb, hsb⟩ := ihr`
  * The same goal, with `ha : eval ρ l = .ok a`, `hsa : shape a = s`, `hb : eval ρ r = .ok b` and `hsb : shape b = s`.
*
  * The three `have` lines
  * The same goal, with `hab : shape a = shape b`. `congrArg Prod.fst hab` and `congrArg Prod.snd hab` take the components of both sides, `hr : a.rows = b.rows` and `hc : a.cols = b.cols`.
*
  * `refine ⟨sumMatrix a b hr hc, ?_, hsa⟩`
  * `⊢ eval ρ (l.add r) = .ok (sumMatrix a b hr hc)`. Lean accepts `hsa` as the second component, because the shape of the sum is by definition the shape of `a`.
*
  * `rw [eval_add, ha, hb]`
  * `⊢ ((Except.ok a).bind fun a => (Except.ok b).bind fun b => addMatrices a b) = .ok (sumMatrix a b hr hc)`
*
  * `exact addMatrices_ok a b hr hc`
  * No goals. Both `bind`s of `.ok` compute, and the equation that remains is Lemma 2.3 (a).
:::

For $`E`, `fitsA` and `bigE_shape` give the promised success in $`ρ_A` without running anything. The witness is $`S`, the value that Chapter 2 computed.

```lean (name := safetyE)
example : ∃ m, eval ρA bigE = .ok m ∧ shape m = (2, 3) := safety fitsA bigE_shape
```

# Completeness, and what a failed check means
%%%
tag := "completeness"
%%%

Safety goes from a passed check to a successful run. *Completeness* goes back from a successful run to the check. If $`e` evaluates to a matrix in an environment that fits $`Γ`, the check passes with the shape of that matrix.

*Theorem 8.7 (Completeness).* If $`ρ` fits $`Γ` and $`\mathrm{eval}\ ρ\ e=\mathrm{ok}(m)`, then $`Γ⊢e:\mathrm{shape}(m)`.

_Proof._ By structural induction on $`e`, for every $`m`. For $`⟨n⟩` the value $`m` is $`n`, and Lit applies. For $`x` the value is $`ρ(x)`, the fit turns $`\mathrm{shape}(ρ(x))` into $`Γ(x)`, and Var applies. For $`T(c)`, success means that $`c` succeeded with some $`n` and $`m=τ(n)`. The induction hypothesis gives $`Γ⊢c:\mathrm{shape}(n)`, and rule T gives $`\mathrm{swap}(\mathrm{shape}(n))`, the shape of $`τ(n)`.

For $`l+r`, success means that $`l` gave $`a`, $`r` gave $`b` and $`\mathrm{add}(a,b)=\mathrm{ok}(m)`. By Lemma 2.3 (b) the shapes of $`a` and $`b` are equal, since otherwise the addition would fail. So $`m` is the sum and has the shape of $`a` and of $`b`. The induction hypotheses and rule Add give $`Γ⊢l+r:\mathrm{shape}(a)`. □

Together, Theorems 8.6 and 8.7 say that in a fitting environment the check passes exactly when evaluation succeeds. A failed check therefore predicts a failed run.

*Corollary 8.8 (A failed check predicts a failed run).* If $`ρ` fits $`Γ` and $`\mathrm{shapeOf}\ Γ\ e=\mathrm{none}`, then $`\mathrm{eval}\ ρ\ e=\mathrm{error}(d)` for some error $`d`.

_Proof._ Suppose that $`\mathrm{eval}\ ρ\ e=\mathrm{ok}(m)`. Theorem 8.7 gives $`Γ⊢e:\mathrm{shape}(m)`, and Theorem 8.4 turns it into $`\mathrm{shapeOf}\ Γ\ e=\mathrm{some}(\mathrm{shape}(m))`, which is not $`\mathrm{none}`. So the result is an error. □

In the Lean proof of Theorem 8.7, each case splits on the results of the children with `cases … with`, as in Theorem 3.3. In the case of an addition, `change` restates the hypothesis as `addMatrices a b = .ok m`. `by_cases` then chooses between the two parts of Lemma 2.3. In the branch of different shapes, `h` equates an error with `.ok m`, and `cases h` closes it.

```lean (name := complete)
theorem complete {Γ : ShapeEnv} {ρ : Env} {e : Expr} {m : Matrix}
    (hfit : Fits Γ ρ) (h : eval ρ e = .ok m) : HasShape Γ e (shape m) := by
  induction e generalizing m with
  | lit n =>
    cases h
    exact .lit n
  | var x =>
    cases h
    rw [hfit x]
    exact .var x
  | trans c ih =>
    cases hc : eval ρ c with
    | error d => rw [eval_trans, hc] at h; cases h
    | ok n =>
      rw [eval_trans, hc] at h
      cases h
      exact .trans (ih hc)
  | add l r ihl ihr =>
    cases hl : eval ρ l with
    | error d => rw [eval_add, hl] at h; cases h
    | ok a =>
      cases hr : eval ρ r with
      | error d => rw [eval_add, hl, hr] at h; cases h
      | ok b =>
        rw [eval_add, hl, hr] at h
        change addMatrices a b = .ok m at h
        by_cases hab : a.rows = b.rows ∧ a.cols = b.cols
        · rw [addMatrices_ok a b hab.1 hab.2] at h
          cases h
          change HasShape Γ (.add l r) (shape a)
          have hs : shape b = shape a := by
            simp only [shape, hab.1, hab.2]
          have hb := ihr hr
          rw [hs] at hb
          exact .add (ihl hl) hb
        · rw [addMatrices_mismatch a b hab] at h
          cases h

theorem shapeOf_none {Γ : ShapeEnv} {ρ : Env} {e : Expr}
    (hfit : Fits Γ ρ) (h : shapeOf Γ e = none) : ∃ d, eval ρ e = .error d := by
  cases he : eval ρ e with
  | error d => exact ⟨d, rfl⟩
  | ok m =>
    have hs := hasShape_iff.mp (complete hfit he)
    rw [h] at hs
    cases hs
```

Both results need the fit. $`Γ_A` passes $`E`, yet $`E` fails in $`ρ_D`. There is no contradiction, because $`ρ_D` does not fit $`Γ_A`: its $`x` is 3×1, not 2×3. In Lean, `h "x"` is the equation for the name $`x`. After `revert`, `decide` computes both shapes and refutes it.

```lean (name := notFits)
example : ¬ Fits ΓA ρD := by
  intro h
  have hx := h "x"
  revert hx
  decide
```

The exact match between the check and the run is a property of this small language. Every subexpression of an expression is evaluated, so every addition is reached and its shapes are compared. In a language with a conditional, the check must examine both branches while a run takes only one. A safe check then rejects some programs whose ill-shaped branch never runs. In a language with division, a run may fail because of an entry, and no check of shapes can see that.

# Optimization and code generation keep shapes
%%%
tag := "shapes-preserved"
%%%

The compiler of Chapter 7 does not run the expression that the programmer wrote. It optimizes the expression and runs the generated code. A guarantee about $`e` helps only if it survives both steps.

*Theorem 8.9 (Optimization keeps shapes).* If $`Γ⊢e:s`, then $`Γ⊢\mathrm{opt}(e):s`.

No environment appears in the statement. The theorem also follows from Theorems 5.3, 8.6 and 8.7 by evaluating in an environment that fits $`Γ`, but such an environment would first have to be built. The direct proof needs only the rules.

_Proof._ By rule induction on $`Γ⊢e:s`. For Lit and Var, $`\mathrm{opt}` leaves a leaf unchanged. For Add, $`\mathrm{opt}(l+r)=\mathrm{opt}(l)+\mathrm{opt}(r)`, and rule Add applies to the induction hypotheses. For T, $`\mathrm{opt}(T(e))=\mathrm{cancelPair}(\mathrm{opt}(e))` by Definition 5.1, and the induction hypothesis gives $`Γ⊢\mathrm{opt}(e):s`. The goal is $`Γ⊢\mathrm{cancelPair}(\mathrm{opt}(e)):\mathrm{swap}(s)`.

* _If $`\mathrm{opt}(e)=T(d)`,_ $`\mathrm{cancelPair}` returns $`d`. By inversion, the derivation of $`Γ⊢T(d):s` ends with rule T, so $`s=\mathrm{swap}(s')` with $`Γ⊢d:s'`. The goal asks for $`Γ⊢d:\mathrm{swap}(\mathrm{swap}(s'))`, and $`\mathrm{swap}(\mathrm{swap}(s'))=s'`.
* _Otherwise_ $`\mathrm{cancelPair}` puts a $`T` around $`\mathrm{opt}(e)`, and rule T gives $`Γ⊢T(\mathrm{opt}(e)):\mathrm{swap}(s)`. □

In Lean, `change` exposes `cancelPair (opt _)`, the unfolded form of `opt (.trans _)`. `cases` splits a variable, not an expression such as `opt e`, so `generalize opt _ = c at ih` first replaces `opt _` by a new variable `c`, in the goal and in `ih`. In the branch `trans d`, `cases ih` is the inversion. Then `simpa [cancelPair] using hd` simplifies the goal and `hd` with `cancelPair` and the simp lemma `Prod.swap_swap` of the library, and closes the goal with the simplified `hd`.

```lean (name := opt_hasShape)
theorem opt_hasShape {Γ : ShapeEnv} {e : Expr} {s : Shape}
    (h : HasShape Γ e s) : HasShape Γ (opt e) s := by
  induction h with
  | lit m => exact .lit m
  | var x => exact .var x
  | add _ _ ihl ihr => exact .add ihl ihr
  | trans _ ih =>
    change HasShape Γ (cancelPair (opt _)) _
    generalize opt _ = c at ih
    cases c with
    | trans d =>
      cases ih with
      | trans hd => simpa [cancelPair] using hd
    | lit m => exact .trans ih
    | var x => exact .trans ih
    | add l r => exact .trans ih
```

Code generation needs no new theorem about shapes. Theorem 7.2 already gives the result of the generated code from the result of the source.

*Corollary 8.10 (Checked code is safe).* If $`ρ` fits $`Γ` and $`Γ⊢e:s`, then for every stack $`t`, $`\mathrm{run}\ ρ\ (G(\mathrm{opt}(e)))\ t=\mathrm{ok}(m::t)` for some $`m` with $`\mathrm{shape}(m)=s`.

_Proof._ Theorem 8.9 gives $`Γ⊢\mathrm{opt}(e):s`. Safety gives $`\mathrm{eval}\ ρ\ (\mathrm{opt}(e))=\mathrm{ok}(m)` with $`\mathrm{shape}(m)=s`, and Theorem 7.2 turns this into the run. □

Corollary 7.3 excluded only stack underflow. For a checked expression, Corollary 8.10 excludes every error: before the code runs, we know that it succeeds and which shape it leaves on top of the stack.

```lean (name := compiled_safe)
theorem compiled_safe {Γ : ShapeEnv} {ρ : Env} {e : Expr} {s : Shape}
    (hfit : Fits Γ ρ) (h : HasShape Γ e s) (st : Stack) :
    ∃ m, run ρ (compile (opt e)) st = .ok (m :: st) ∧ shape m = s := by
  obtain ⟨m, hm, hs⟩ := safety hfit (opt_hasShape h)
  exact ⟨m, by rw [compile_stack, hm], hs⟩
```

For $`E` on the initial stack $`[D]` of Chapter 7, the corollary promises a 2×3 matrix on top of $`D`. Chapter 7 ran this code by hand and found $`[S,D]`.

```lean (name := compiledE)
example : ∃ m, run ρA (compile (opt bigE)) [D] = .ok [m, D] ∧ shape m = (2, 3) :=
  compiled_safe fitsA bigE_shape [D]
```

To see how static *shape* checking, optimization, big-step evaluation, and stack-machine execution hand invariants to one another on a compound *expression tree*, trace $`e_{\star}=⟨B⟩+T(T(x+⟨B⟩))` (written `nestedRaw = .add (.lit B) bigE`) under $`Γ_A` and $`ρ_A`, with saved *stack* $`[D]` and caller *continuation* $`k=[\mathrm{transpose}]`. Unlike $`E`, where `opt` strips two outer transposes at the root, $`e_{\star}` hides its double *transpose* inside the right operand of an addition, and its compiled code temporarily reaches stack depth 4 before handing control to $`k`. Under $`Γ_D`, by contrast, `shapeOf ΓD nestedRaw` returns `none` before a single *instruction* runs.

:::table +header
*
  * Stage
  * Representation of $`e_{\star}`
  * Theorem applied
  * Invariant guaranteed at this stage
*
  * 1. Source shape check
  * `nestedRaw = .add (.lit B) bigE` (7 nodes)
  * `HasShape.add`
  * `HasShape ΓA nestedRaw (2, 3)` without reading matrix entries
*
  * 2. Optimizer IR pass
  * `opt nestedRaw = nested` (`⟨B⟩ + (x + ⟨B⟩)`, 5 nodes)
  * `opt_hasShape` (Theorem 8.9)
  * `HasShape ΓA (opt nestedRaw) (2, 3)` and `NoPair (opt nestedRaw)`
*
  * 3. Big-step evaluation
  * `eval ρA (opt nestedRaw)` in `Fits ΓA ρA`
  * `safety` (Theorem 8.6)
  * `.ok (B + S)` with `shape (B + S) = (2, 3)` and rows $`[[0,1,2],[3,4,5]]`
*
  * 4. Stack execution `++ k`
  * `compile (opt nestedRaw) ++ [.transpose]` on `[D]`
  * `compiled_safe` + `run_append`
  * Generated prefix leaves `[B + S, D]`; continuation `[.transpose]` yields `[τ(B + S), D]` ($`3\times 2` above $`3\times 1`)
:::

```lean -keep
def nestedRaw : Expr := .add (.lit B) bigE

example : opt nestedRaw = nested := rfl

example : HasShape ΓA nestedRaw (2, 3) :=
  .add (.lit B) bigE_shape

example : shapeOf ΓD nestedRaw = none := rfl

example : ∃ m, run ρA (compile (opt nestedRaw)) [D] = .ok [m, D] ∧ shape m = (2, 3) :=
  compiled_safe fitsA (.add (.lit B) bigE_shape) [D]

#guard Chapter06.observeStack (run ρA (compile (opt nestedRaw) ++ [.transpose]) [D]) ==
  .ok [((3, 2), [[0, 3], [1, 4], [2, 5]]), ((3, 1), [[2], [1], [0]])]
```

# Going further
%%%
tag := "ch08-going-further"
%%%

The main line ends with Corollary 8.10. This section asks whether a check can also predict which error a run reports, and how the rules change for the shape rules of real array languages.

## Predicting the first error
%%%
tag := "static-first-error"
%%%

Corollary 8.8 says that a run fails, but not with which error. In $`Γ_D` the check of $`E` gives $`\mathrm{none}`, while the run in $`ρ_D` reports $`\mathrm{mismatch}(3×1,\,2×3)`. A check can report the same pair. Let its result be a shape or an error of Definition 2.2, and let an addition of two different shapes $`p` and $`q` give $`\mathrm{error}(\mathrm{mismatch}(p,q))`.

With an error to report, the order of the children matters again. Take the expression `competing` of §2.6.2, $`(x+y)+(T(x)+y)`, in $`Γ_A`. Its left addition fails with $`\mathrm{mismatch}(2×3,\,3×1)` and its right addition with $`\mathrm{mismatch}(3×2,\,3×1)`. A check that examines the left child of an addition first reports the first pair, the error that `eval` reports in $`ρ_A`. A check that examines the right child first reports the second pair.

Only the left-first check can satisfy the theorem we want: in every fitting environment, the check gives the shape of the value or the first error of the run. Its proof is an induction like that of Theorem 8.7, with one more case for each error that a child passes on. Homework [C08-ERROR](chapter-08/index.html#C08-ERROR) carries out this proof.

## Broadcasting and matrix multiplication
%%%
tag := "other-shape-rules"
%%%

Rule Add asks for equal shapes, as Definition 2.1 does. NumPy and JAX broadcast instead. They compare two shapes axis by axis. On each axis the two lengths must be equal or one of them must be 1, and the result has the other length. A rule for such an addition computes the shape of the result instead of requiring one shape for both operands.

Matrix multiplication needs the inner lengths to agree and keeps the outer ones.

$$`\dfrac{Γ⊢e_1:(r,k)\quad Γ⊢e_2:(k,c)}{Γ⊢e_1\mathbin{@}e_2:(r,c)}\;\textsf{MatMul}`

With either rule, the shape of the result is a function of the shapes of the operands. Definition 8.1 grows by one clause and Theorem 8.4 by one case. Safety needs one new fact about values: the operation succeeds on operands of such shapes and returns a matrix of the computed shape. That fact plays the role of Lemma 2.3 (a), and completeness needs the counterpart of Lemma 2.3 (b).

# Summary
%%%
tag := "ch08-summary"
number := false
%%%

The numbered definitions and results of this chapter:

:::table +header
*
  * Number
  * Statement
  * Lean name
*
  * Definition 8.1
  * $`\mathrm{shapeOf}\ Γ\ e` computes $`\mathrm{some}(s)` from the shapes that $`Γ` gives to the names, or $`\mathrm{none}` when an addition meets two different shapes.
  * `Shape`, `ShapeEnv`, `shapeOf`
*
  * Definition 8.2
  * $`Γ⊢e:s` is derived by the rules Lit, Var, T and Add. Add requires one shape for both operands.
  * `HasShape`
*
  * Definition 8.3
  * $`ρ` fits $`Γ` when $`\mathrm{shape}(ρ(x))=Γ(x)` for every name $`x`.
  * `Fits`
*
  * Theorem 8.4
  * $`Γ⊢e:s` if and only if $`\mathrm{shapeOf}\ Γ\ e=\mathrm{some}(s)`.
  * `hasShape_iff`
*
  * Corollary 8.5
  * An expression has at most one shape in $`Γ`.
  * `hasShape_unique`
*
  * Theorem 8.6
  * If $`ρ` fits $`Γ` and $`Γ⊢e:s`, then $`e` evaluates in $`ρ` to $`\mathrm{ok}(m)` with $`\mathrm{shape}(m)=s`.
  * `safety`
*
  * Theorem 8.7
  * If $`ρ` fits $`Γ` and $`e` evaluates to $`\mathrm{ok}(m)`, then $`Γ⊢e:\mathrm{shape}(m)`.
  * `complete`
*
  * Corollary 8.8
  * If $`ρ` fits $`Γ` and $`\mathrm{shapeOf}\ Γ\ e=\mathrm{none}`, then $`e` evaluates in $`ρ` to an error.
  * `shapeOf_none`
*
  * Theorem 8.9
  * Optimization keeps the shape: $`Γ⊢e:s` implies $`Γ⊢\mathrm{opt}(e):s`.
  * `opt_hasShape`
*
  * Corollary 8.10
  * If $`ρ` fits $`Γ` and $`Γ⊢e:s`, then $`G(\mathrm{opt}(e))` pushes a matrix of shape $`s` on every initial stack.
  * `compiled_safe`
:::

The central theorems rely only on `propext`, the standard axiom that the theorems of Chapters 5 and 7 also use. This chapter adds no axiom.

```lean (name := axioms)
#print axioms hasShape_iff
#print axioms hasShape_unique
#print axioms safety
#print axioms complete
#print axioms shapeOf_none
#print axioms opt_hasShape
#print axioms compiled_safe
```

```leanOutput axioms
'Chapter08.hasShape_iff' depends on axioms: [propext]
```

```leanOutput axioms
'Chapter08.hasShape_unique' depends on axioms: [propext]
```

```leanOutput axioms
'Chapter08.safety' depends on axioms: [propext]
```

```leanOutput axioms
'Chapter08.complete' depends on axioms: [propext]
```

```leanOutput axioms
'Chapter08.shapeOf_none' depends on axioms: [propext]
```

```leanOutput axioms
'Chapter08.opt_hasShape' depends on axioms: [propext]
```

```leanOutput axioms
'Chapter08.compiled_safe' depends on axioms: [propext]
```

The Lean constructs of this chapter, in the order of the sections. The last column says whether a construct is new here or applies one from an earlier chapter in a new way.

:::table +header
*
  * Construct
  * What it does
  * Status
*
  * `Option`, `some`, `none`, `Option.map f`
  * A value that may be missing; `Option.map f` applies `f` inside `some` and leaves `none` alone.
  * New
*
  * `match a, b with`
  * Matches two values at once; a pattern `_, _` catches every combination that the earlier patterns leave.
  * New
*
  * `Prod.swap` behind an `abbrev`
  * The library swap of a pair. `s.swap` finds it through `abbrev Shape := Nat × Nat`, and its simp lemma `Prod.swap_swap` comes with it.
  * New
*
  * `cases h` on an inductive predicate
  * Inversion: only the constructors whose conclusion fits `h` remain, and their premises become hypotheses.
  * Chapter 3, applied in §8.2 and §8.6
*
  * `refine ⟨w, ?_, ?_⟩`
  * Gives the witness of an existential statement now and leaves each `?_` as a goal.
  * New
*
  * `congrArg Prod.fst h`
  * Takes the first components of the two sides of an equation between pairs.
  * Chapter 7, applied to pairs in §8.4
*
  * `generalize t = c at h`
  * Replaces the expression `t` by a new variable `c` in the goal and in `h`, so that `cases c` can split it.
  * New
*
  * `simpa [lemmas] using h`
  * Simplifies the goal and `h` with the same lemmas and closes the goal with the simplified `h`.
  * New
:::

::::proofExercise "Board exercise — Why weakening safety to ∃ m, eval ρ e = .ok m gets stuck on Add"
Suppose someone states a weaker safety theorem `weak_safety : Fits Γ ρ → HasShape Γ e s → ∃ m, eval ρ e = .ok m` without `shape m = s` in the conclusion, and tries to prove it directly by rule induction on `HasShape Γ e s`. Write down the exact hypotheses and goal in the `add` case, and show why the branch cannot be completed.

1. In the `add` case we have `hl : HasShape Γ l s`, `hr : HasShape Γ r s`, and the two weak induction hypotheses `ihl : ∃ a, eval ρ l = .ok a` and `ihr : ∃ b, eval ρ r = .ok b`.
2. Unpacking `ihl` and `ihr` yields matrices `a` and `b` with `eval ρ (l.add r) = addMatrices a b`, so we need `a.rows = b.rows ∧ a.cols = b.cols` to apply `addMatrices_ok`.
3. Yet neither `ihl` nor `ihr` recorded `shape a = s` or `shape b = s`! Knowing only that `HasShape Γ l s` and `eval ρ l = .ok a` does not link `shape a` to `s` unless we already proved `shape a = s` alongside `eval ρ l = .ok a`. Strengthening the conclusion to `∃ m, eval ρ e = .ok m ∧ shape m = s` carries that link automatically!
::::

# Further reading
%%%
tag := "ch08-further"
number := false
%%%

* Benjamin C. Pierce, _Types and Programming Languages_, MIT Press, 2002, Chapter 8 “Typed Arithmetic Expressions”, §8.3 “Safety = Progress + Preservation”. Safety for a small-step semantics, where it splits into two lemmas, progress and preservation.
* Tobias Nipkow and Gerwin Klein, [_Concrete Semantics with Isabelle/HOL_](https://concrete-semantics.org/), Springer, 2014, §9.1 “Typed IMP”. A type system for a language with statements, with its soundness proved in a proof assistant.
* The JAX authors, [`jax.eval_shape`](https://docs.jax.dev/en/latest/_autosummary/jax.eval_shape.html), JAX documentation. Computes the shapes and element types of the results of a function by tracing it, without any computation on the data.
* NumPy developers, [Broadcasting](https://numpy.org/doc/stable/user/basics.broadcasting.html), NumPy user guide. The rule for adding arrays of different shapes that §8.7.2 describes.

# Exercises
%%%
tag := "ch08-exercises"
number := false
%%%

These are hand inferences of shapes and short Lean proofs about the rules of §8.2. Infer each shape on paper before you fill in a value. Copying a starter file and running the checker work as described at the head of the [Chapter 1 exercises](chapter-01/index.html#ch01-exercises).

## C08-INFER · Shapes by hand ★
%%%
tag := "C08-INFER"
%%%

The expression $`\mathrm{nested}=⟨B⟩+(x+⟨B⟩)` of §7.2 has two additions. On paper, infer the shape of each of its subexpressions in $`Γ_A` and in $`Γ_D`, as in the table of §8.1, and mark the addition at which the check fails. Then fill in `nestedOnA` and `nestedOnD` with the results of `shapeOf`, and `transSumOnA` with its result for $`T(x)+T(⟨B⟩)` in $`Γ_A`.

```
cp -n exercises/08/C08-INFER.lean MyC08Infer.lean
python3 check_exercise.py C08-INFER MyC08Infer.lean
```

Hint: work from the leaves up. In $`Γ_D`, settle the inner addition first; the outer one uses its result.

[Solution ↓](chapter-08/index.html#sol-C08-INFER)

## C08-RULES · Writing derivations ★★
%%%
tag := "C08-RULES"
%%%

`nested_shape` states $`Γ_A⊢\mathrm{nested}:2×3`, and `transSum_shape` states $`Γ_A⊢T(x)+T(⟨B⟩):3×2`. Draw each derivation tree on paper first, as §8.2 does for $`E`, then write it as a term built from the constructors of `HasShape`, with `bigE_shape` as the model. Finally show by inversion that $`\mathrm{nested}` has no shape in $`Γ_D` (`nested_no_shape`), as the example after `bigE_shape` does for $`x+⟨B⟩`.

```
cp -n exercises/08/C08-RULES.lean MyC08Rules.lean
python3 check_exercise.py C08-RULES MyC08Rules.lean
```

Hint: a constructor applied to derivations of its premises is a derivation of its conclusion, so the term nests as the tree does. In `nested_no_shape` the first `cases` gives the premises of the outer Add, and the failure lies in the inner one.

[Solution ↓](chapter-08/index.html#sol-C08-RULES)

## C08-UNIQUE · Uniqueness from the rules ★★
%%%
tag := "C08-UNIQUE"
%%%

Corollary 8.5 obtained uniqueness from Theorem 8.4. Prove it again from the rules alone, by rule induction on the first derivation and without Theorem 8.4 (`unique_by_rules`). On paper, write for each case which property of the four rules the proof uses.

```
cp -n exercises/08/C08-UNIQUE.lean MyC08Unique.lean
python3 check_exercise.py C08-UNIQUE MyC08Unique.lean
```

Hint: the induction hypothesis must hold for every second shape, so generalize $`s_2` with `generalizing` (introduced in Chapter 6, §6.5, and used for the initial stack in Chapter 7's `compile_stack`). In each case `cases h₂` is inversion: one rule alone ends a derivation for that form of expression.

[Solution ↓](chapter-08/index.html#sol-C08-UNIQUE)

# Homework
%%%
tag := "ch08-homework"
number := false
%%%

C08-SAFE proves safety for the right-first evaluator of Chapter 2, and C08-ERROR replaces the `none` of the check by the error that the run reports. C08-SCALE extends the shape rules to the scalar multiple. Copying a starter file and checking it work as in the exercises.

## C08-SAFE · Safety for right-first evaluation ★★
%%%
tag := "C08-SAFE"
%%%

`evalRight` of §2.6.3 evaluates the right child of an addition first. Prove safety for it (`safe_right`). The starter file contains the Lit, Var and T cases, so only the Add case is left. Then answer on paper: §8.7.1 shows that the two orders report different errors, so why can the order not matter for safety?

```
cp -n exercises/08/C08-SAFE.lean MyC08Safe.lean
python3 check_exercise.py C08-SAFE MyC08Safe.lean
```

Hint: follow the table of §8.4. `evalRight` has no equation like `eval_add`, so `simp only [evalRight, ha, hb]` unfolds it and substitutes both results, as in the T case. Check which matrix `addMatrices` takes first.

[Solution ↓](chapter-08/index.html#sol-C08-SAFE)

## C08-ERROR · A check that predicts the first error ★★★
%%%
tag := "C08-ERROR"
%%%

§8.7.1 describes a check whose result is a shape or an error of Definition 2.2. Write the addition clause of `check`. If the left child fails, the clause reports its error, and otherwise, if the right child fails, that error. If the two children have shapes $`p` and $`q`, it gives $`p` when $`p=q` and $`\mathrm{mismatch}(p,q)` otherwise. Then prove that in every fitting environment the check gives the shape of the value or the error of the run (`check_eval`). On paper, write what a check that examines the right child first reports for `competing` in $`Γ_A`, and why it cannot satisfy `check_eval`.

```
cp -n exercises/08/C08-ERROR.lean MyC08Error.lean
python3 check_exercise.py C08-ERROR MyC08Error.lean
```

Hint: use induction on $`e`. In the Add case, rewrite with the definition of `check`, both induction hypotheses and `eval_add`, then split with `cases eval ρ l` and `cases eval ρ r`. In the last case, split on the condition of Lemma 2.3 with `by_cases`, as in Theorem 8.7. Once the condition of the `if` is known, `simp only [h, ↓reduceIte]` picks its branch.

[Solution ↓](chapter-08/index.html#sol-C08-ERROR)

## C08-SCALE · Shapes of scalar multiples ★★
%%%
tag := "C08-SCALE"
%%%

This homework continues the scalar-multiplication thread with `SExpr` and `seval` from Chapter 2. `sshapeOf` and `SHasShape` extend Definitions 8.1 and 8.2 to $`a·e`, and the new rule Scale gives $`a·e` the shape of $`e`. Fill in the new clause of `sshapeOf` and prove safety for the extended language (`ssafety`). Finally fill in `zeroScaledOnD` with the shape of $`0·(x+⟨B⟩)` in $`Γ_D`, and write in one sentence how it agrees with `zeroOnD` of [C07-SCALE](chapter-07/index.html#C07-SCALE).

```
cp -n exercises/08/C08-SCALE.lean MyC08Scale.lean
python3 check_exercise.py C08-SCALE MyC08Scale.lean
```

Hint: the new case of `ssafety` has the shape of the T case, with `seval_scale` in place of `eval_trans`. By definition `scaleMatrix a m` has the rows and columns of `m`, so its shape is that of `m`.

[Solution ↓](chapter-08/index.html#sol-C08-SCALE)

# Solutions
%%%
tag := "ch08-solutions"
number := false
%%%

The Lean block of each solution fills in the `sorry` of the starter file. Placed after the `import` and `open` lines at the head of the starter file, it passes the checker.

## C08-INFER
%%%
tag := "sol-C08-INFER"
%%%

In $`Γ_A`, the inner addition $`x+⟨B⟩` adds two 2×3 shapes and has shape 2×3, and so does the outer one. In $`Γ_D`, the inner addition meets 3×1 and 2×3 and gives $`\mathrm{none}`, so the outer addition gives $`\mathrm{none}` without comparing shapes. For $`T(x)+T(⟨B⟩)` in $`Γ_A`, both transposes turn 2×3 into 3×2, and the sum has shape 3×2.

```lean -keep
def nestedOnA : Option Shape := some (2, 3)

def nestedOnD : Option Shape := none

def transSumOnA : Option Shape := some (3, 2)
```

## C08-RULES
%%%
tag := "sol-C08-RULES"
%%%

The derivation of `nested_shape` ends with Add, whose premises are Lit for $`⟨B⟩` and the derivation of $`x+⟨B⟩` from §8.2. In `transSum_shape` each premise of Add ends with T, and Lean checks that $`\mathrm{swap}(2,3)` is 3×2 by computation. In `nested_no_shape` the first `cases` gives the premises of the outer Add, `cases hr` those of the inner Add, and the last two `cases` find no shape that is both $`Γ_D(x)` and the shape of $`B`.

```lean -keep
theorem nested_shape : HasShape ΓA nested (2, 3) :=
  .add (.lit B) (.add (.var "x") (.lit B))

theorem transSum_shape :
    HasShape ΓA (.add (.trans (.var "x")) (.trans (.lit B))) (3, 2) :=
  .add (.trans (.var "x")) (.trans (.lit B))

theorem nested_no_shape (s : Shape) : ¬ HasShape ΓD nested s := by
  intro h
  cases h with
  | add hl hr =>
    cases hr with
    | add hx hb =>
      cases hx
      cases hb
```

## C08-UNIQUE
%%%
tag := "sol-C08-UNIQUE"
%%%

Each case inverts the second derivation. For a leaf, the rule fixes the shape, so both shapes are the same. For $`T(e)`, both derivations end with T, and the induction hypothesis makes the two shapes of $`e` equal, so their swaps are equal. For $`l+r`, both end with Add, and the induction hypothesis for $`l` alone is enough. The proof uses two properties of the rules: each form of expression has exactly one rule, and each rule computes its shape from the shapes of its premises.

```lean -keep
theorem unique_by_rules {Γ : ShapeEnv} {e : Expr} {s₁ s₂ : Shape}
    (h₁ : HasShape Γ e s₁) (h₂ : HasShape Γ e s₂) : s₁ = s₂ := by
  induction h₁ generalizing s₂ with
  | lit m =>
    cases h₂
    rfl
  | var x =>
    cases h₂
    rfl
  | trans _ ih =>
    cases h₂ with
    | trans h => rw [ih h]
  | add _ _ ihl _ =>
    cases h₂ with
    | add hl _ => exact ihl hl
```

## C08-SAFE
%%%
tag := "sol-C08-SAFE"
%%%

The Add case is that of Theorem 8.6. `simp only [evalRight, ha, hb]` turns `evalRight` into `addMatrices a b`, because the last line of `evalRight` keeps the left operand first. The order cannot matter for safety, because in a checked expression neither child fails: both orders compute the same two values and the same sum. The order decides only which error is reported, and safety excludes every error.

```lean -keep
theorem safe_right {Γ : ShapeEnv} {ρ : Env} {e : Expr} {s : Shape}
    (hfit : Fits Γ ρ) (h : HasShape Γ e s) :
    ∃ m, evalRight ρ e = .ok m ∧ shape m = s := by
  induction h with
  | lit m => exact ⟨m, rfl, rfl⟩
  | var x => exact ⟨ρ x, rfl, hfit x⟩
  | trans _ ih =>
    obtain ⟨m, hm, hs⟩ := ih
    refine ⟨transpose m, ?_, ?_⟩
    · simp only [evalRight, hm]
      rfl
    · rw [← hs]
      rfl
  | add _ _ ihl ihr =>
    obtain ⟨a, ha, hsa⟩ := ihl
    obtain ⟨b, hb, hsb⟩ := ihr
    have hab : shape a = shape b := hsa.trans hsb.symm
    have hr : a.rows = b.rows := congrArg Prod.fst hab
    have hc : a.cols = b.cols := congrArg Prod.snd hab
    refine ⟨sumMatrix a b hr hc, ?_, hsa⟩
    simp only [evalRight, ha, hb]
    exact addMatrices_ok a b hr hc
```

## C08-ERROR
%%%
tag := "sol-C08-ERROR"
%%%

The clause first matches the error of the left child, then the error of the right child, as `eval` checks its children. In `check_eval`, the leaves are `rfl` or `Fits`. In the T case `cases eval ρ c` splits both sides at once. In the Add case, after the two `cases`, only the comparison is left, and `by_cases` with Lemma 2.3 gives both outcomes. In the mismatch branch the two errors agree because `addMatrices` reports the pair in the same order.

A check that examines the right child first reports $`\mathrm{mismatch}(3×2,\,3×1)` for `competing` in $`Γ_A`, while `eval` in $`ρ_A` reports $`\mathrm{mismatch}(2×3,\,3×1)`; since $`ρ_A` fits $`Γ_A`, `check_eval` fails for it.

```lean -keep
def check (Γ : ShapeEnv) : Expr → Except EvalError Shape
  | .lit m => .ok (shape m)
  | .var x => .ok (Γ x)
  | .trans e =>
    match check Γ e with
    | .ok s => .ok s.swap
    | .error d => .error d
  | .add l r =>
    match check Γ l, check Γ r with
    | .error d, _ => .error d
    | .ok _, .error d => .error d
    | .ok p, .ok q => if p = q then .ok p else .error (.shapeMismatch p q)

theorem check_eval {Γ : ShapeEnv} {ρ : Env} (hfit : Fits Γ ρ) (e : Expr) :
    check Γ e =
      match eval ρ e with
      | .ok m => .ok (shape m)
      | .error d => .error d := by
  induction e with
  | lit m => rfl
  | var x =>
    simp only [check, eval]
    rw [hfit x]
  | trans c ih =>
    rw [check, ih, eval_trans]
    cases eval ρ c <;> rfl
  | add l r ihl ihr =>
    rw [check, ihl, ihr, eval_add]
    cases eval ρ l with
    | error d => rfl
    | ok a =>
      cases eval ρ r with
      | error d => rfl
      | ok b =>
        change _ = (match addMatrices a b with
          | .ok m => (.ok (shape m) : Except EvalError Shape)
          | .error d => .error d)
        by_cases hab : a.rows = b.rows ∧ a.cols = b.cols
        · rw [addMatrices_ok a b hab.1 hab.2]
          have h : shape a = shape b := by simp only [shape, hab.1, hab.2]
          simp only [h, ↓reduceIte]
          rw [← h]
          rfl
        · rw [addMatrices_mismatch a b hab]
          have h : shape a ≠ shape b := by
            intro h
            exact hab ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
          simp only [h, ↓reduceIte]
```

## C08-SCALE
%%%
tag := "sol-C08-SCALE"
%%%

The new clause gives $`a·e` the shape of $`e`. The Scale case of `ssafety` takes the witness $`m` of the child, and `scaleMatrix a m` has the shape of $`m` by definition, so `hs` serves as the second component. The other cases are those of Theorem 8.6 with `seval` for `eval`. In $`Γ_D`, the addition inside $`0·(x+⟨B⟩)` meets 3×1 and 2×3, so `zeroScaledOnD` is $`\mathrm{none}`. This agrees with `zeroOnD` of C07-SCALE: the code fails with $`\mathrm{mismatch}(3×1,\,2×3)` at the same addition, before the factor 0 reaches any matrix.

```lean -keep
def sshapeOf (Γ : ShapeEnv) : SExpr → Option Shape
  | .lit m => some (shape m)
  | .var x => some (Γ x)
  | .trans e => (sshapeOf Γ e).map Prod.swap
  | .add l r =>
    match sshapeOf Γ l, sshapeOf Γ r with
    | some p, some q => if p = q then some p else none
    | _, _ => none
  | .scale _ e => sshapeOf Γ e

inductive SHasShape (Γ : ShapeEnv) : SExpr → Shape → Prop where
  | lit (m : Matrix) : SHasShape Γ (.lit m) (shape m)
  | var (x : String) : SHasShape Γ (.var x) (Γ x)
  | trans {e : SExpr} {s : Shape} : SHasShape Γ e s → SHasShape Γ (.trans e) s.swap
  | add {l r : SExpr} {s : Shape} :
      SHasShape Γ l s → SHasShape Γ r s → SHasShape Γ (.add l r) s
  | scale (a : Int) {e : SExpr} {s : Shape} : SHasShape Γ e s → SHasShape Γ (.scale a e) s

theorem ssafety {Γ : ShapeEnv} {ρ : Env} {e : SExpr} {s : Shape}
    (hfit : Fits Γ ρ) (h : SHasShape Γ e s) :
    ∃ m, seval ρ e = .ok m ∧ shape m = s := by
  induction h with
  | lit m => exact ⟨m, rfl, rfl⟩
  | var x => exact ⟨ρ x, rfl, hfit x⟩
  | trans _ ih =>
    obtain ⟨m, hm, hs⟩ := ih
    refine ⟨transpose m, ?_, ?_⟩
    · simp only [seval, hm]
      rfl
    · rw [← hs]
      rfl
  | add _ _ ihl ihr =>
    obtain ⟨a, ha, hsa⟩ := ihl
    obtain ⟨b, hb, hsb⟩ := ihr
    have hab : shape a = shape b := hsa.trans hsb.symm
    have hr : a.rows = b.rows := congrArg Prod.fst hab
    have hc : a.cols = b.cols := congrArg Prod.snd hab
    refine ⟨sumMatrix a b hr hc, ?_, hsa⟩
    simp only [seval, ha, hb]
    exact addMatrices_ok a b hr hc
  | scale a _ ih =>
    obtain ⟨m, hm, hs⟩ := ih
    refine ⟨scaleMatrix a m, ?_, hs⟩
    rw [seval_scale, hm]
    rfl

def zeroScaled : SExpr := .scale 0 (.add (.var "x") (.lit B))

def zeroScaledOnD : Option Shape := none
```

```lean -show
end Chapter08
```
