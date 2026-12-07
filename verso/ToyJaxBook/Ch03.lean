import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Ch02

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Structural induction" =>
%%%
tag := "ch03"
file := "chapter-03"
%%%

Chapter 2 gave Toy JAX its source language: `Expr` trees, environments, and `eval`, defined by cases, which returns a matrix or a shape error. There we changed an input and compared runs of the same expression. A run covers one environment, but an optimizer or a compiler transforms every tree it receives, so its correctness must be stated for all expressions and environments.

This chapter adds the first transformation and the proof technique for it. `rebuild` reassembles an expression recursively before it runs. You first choose inputs that expose a faulty candidate, `duplicateAtRoot`. Then you prove `eval_rebuild` by structural induction: each recursive child supplies an induction hypothesis, and you rewrite the corresponding result with it. Chapter 4 needs the same reasoning after a rewrite changes the tree.

*Goals.* By the end of this chapter you can do the following.

* Choose inputs that separate a correct transformation from a faulty one, once by entries and once by a shape error (C03-PROBE).
* For each constructor of `Expr`, say which induction hypotheses the proof receives and where each one rewrites, as in `eval_rebuild`.
* Prove that a transformation preserves evaluation for every expression and environment, using induction together with Chapter 1’s `transpose_twice` (C03-WRAP).
* Prove a property of another recursive type, `Mobile`, by structural induction (C03-WORKSHOP).

```lean -show
namespace Chapter03

open Chapter01 (Matrix sample column transpose transpose_twice)
open Chapter02 (Expr Env eval inputs observe Observation)
```

# Choose inputs that expose the defect
%%%
tag := "ch03-s1"
%%%

We reuse `Expr`, `Env`, and `eval` from Chapter 2. `rebuild` returns both kinds of leaves unchanged. At a transpose it rebuilds one child, and at an addition it rebuilds both children in their original positions.

```lean
def rebuild : Expr → Expr
  | .lit m => .lit m
  | .var name => .var name
  | .trans e => .trans (rebuild e)
  | .add l r => .add (rebuild l) (rebuild r)

def sampleTree : Expr := .add (.trans (.var "x")) (.var "y")

def duplicateAtRoot : Expr → Expr
  | .add l _ => .add (rebuild l) (rebuild l)
  | e => rebuild e
```

`sampleTree` is `transpose x + y`. A rival candidate, `duplicateAtRoot`, puts a second copy of the rebuilt left child in the right position of the root addition. With Chapter 1’s `sample` for x, the transpose is 3×2 with entries \[\[−2, 1\], \[−1, 2\], \[0, 3\]\]. When y has that same value, both candidates return \[\[−4, 2\], \[−2, 4\], \[0, 6\]\].

*Before running the code*, keep x fixed and change only y. Choose one input for which both candidates succeed with different entries, then another for which the correct candidate fails with a shape mismatch and the duplicate succeeds. Predict the shapes and entries or errors in both cases.

::::disclosure
Open after predicting · Check three environments

```
lake build Chapter03
lake env lean Chapter03/Start.lean
```

```lean
def compareCandidates (y : Matrix) :=
  let ρ := inputs sample y
  (observe ρ (rebuild sampleTree), observe ρ (duplicateAtRoot sampleTree))
```

```lean (name := runCandidates)
#eval compareCandidates (transpose sample)
#eval compareCandidates ⟨3, 2, fun _ _ => 1⟩
#eval compareCandidates column
```

```leanOutput runCandidates
(Chapter02.Observation.ok ((3, 2), [[-4, 2], [-2, 4], [0, 6]]),
 Chapter02.Observation.ok ((3, 2), [[-4, 2], [-2, 4], [0, 6]]))
```

```leanOutput runCandidates
(Chapter02.Observation.ok ((3, 2), [[-1, 2], [0, 3], [1, 4]]),
 Chapter02.Observation.ok ((3, 2), [[-4, 2], [-2, 4], [0, 6]]))
```

```leanOutput runCandidates
(Chapter02.Observation.error (Chapter02.EvalError.shapeMismatch (3, 2) (3, 1)),
 Chapter02.Observation.ok ((3, 2), [[-4, 2], [-2, 4], [0, 6]]))
```

Each printed pair lists correct rebuild first and duplicate second. Changing y to a 3×2 matrix of ones gives \[\[−1, 2\], \[0, 3\], \[1, 4\]\] for the rebuild while the duplicate stays the same. With the 3×1 `column` for y, the rebuild gives `shapeMismatch (3, 2) (3, 1)` while the duplicate still returns a 3×2 matrix.
::::

## C03-PROBE · Design two inputs of your own
%%%
tag := "C03-PROBE"
%%%

Construct `sameShapeY` to give different entries at the same shape and `badShapeY` to expose the missing shape error. In `sameShapePrediction` and `badShapePrediction`, record each pair in rebuild, duplicate order. The checker accepts any sizes and entries that distinguish the candidates as requested.

```
lake build Chapter03
cp -n exercises/03/C03-PROBE.lean MyC03Probe.lean
python3 check_exercise.py C03-PROBE MyC03Probe.lean
```

In PowerShell, replace the copy command with `Copy-Item source destination` and use a fresh destination. Rerun the checker after editing for the exercise ID followed by `PASS`. [Solution](chapter-03/index.html#sol-C03-PROBE)

:::disclosure
Hint 1 · Change only an entry

Keep the same shape as the left child and choose an entry different from the corresponding entry on the left.
:::

:::disclosure
Hint 2 · Make the shapes disagree

Change a dimension of y. Which candidate actually uses y as an operand?
:::

# Choose a hypothesis for each recursive call
%%%
tag := "ch03-s2"
%%%

Our goal is `eval ρ (rebuild e) = eval ρ e` for any environment `ρ` and expression `e`. Equal successes contain the same matrix, including its shape and every entry. Equal failures contain the same error and operand shapes. Each recursive call uses the same environment, so fix `ρ` and split the proof by expression constructor.

Draw `transpose x + y` and mark the recursive calls. At the transpose with child x, which equality will make the transpose results agree? After using the equality for the left transpose at the root addition, which equality about the right child is still needed? The equality for the whole parent is the current goal.

:::table +header
*
  * Current node
  * Equalities supplied as induction hypotheses
  * Where to use them
*
  * Literal or input
  * None
  * The leaf equations compute.
*
  * Transpose child
  * `eval ρ (rebuild child) = eval ρ child`
  * The result passed to transpose
*
  * Addition left right
  *
    `eval ρ (rebuild left) = eval ρ left`

    `eval ρ (rebuild right) = eval ρ right`
  *
    The computation of the left result

    The computation of the right result
:::

In Lean, `rfl` closes the leaf cases. In each recursive case, `simp only [rebuild, eval]` unfolds the equations at the current constructor. A transpose rewrites its child result once. The first rewrite for an addition restores only the left result, so the right result still needs its own hypothesis. These equalities cover both `.ok` and `.error`. A left error gives the same early return, while a successful left result lets the evaluator use the matching right result.

```lean
theorem eval_rebuild (ρ : Env) (e : Expr) : eval ρ (rebuild e) = eval ρ e := by
  induction e with
  | lit m => rfl
  | var name => rfl
  | trans child ih =>
    simp only [rebuild, eval]
    rw [ih]
  | add left right ihLeft ihRight =>
    simp only [rebuild, eval]
    rw [ihLeft, ihRight]
```

## C03-WRAP · Insert two transposes at each variable leaf
%%%
tag := "C03-WRAP"
%%%

```lean
def wrapVariables : Expr → Expr
  | .lit m => .lit m
  | .var name => .trans (.trans (.var name))
  | .trans e => .trans (wrapVariables e)
  | .add l r => .add (wrapVariables l) (wrapVariables r)
```

`wrapVariables` wraps each variable leaf in two transposes. Draw the result for `transpose x + y`. Pick one environment that succeeds and one that gives a shape error, and predict the results. Then prove `eval_wrap` in your copy for every environment and expression.

```
lake build Chapter01 Chapter03
cp -n exercises/03/C03-WRAP.lean MyC03Wrap.lean
python3 check_exercise.py C03-WRAP MyC03Wrap.lean
```

[Solution](chapter-03/index.html#sol-C03-WRAP)

:::disclosure
Hint 1 · Find the leaf that changes

At which leaf do two transposes apply to a matrix obtained from the environment?
:::

:::disclosure
Hint 2 · Use an earlier equality

Apply Chapter 1’s transpose\_twice to the looked-up value to rewrite the matrix inside .ok.
:::

:::disclosure
Hint 3 · Mark each recursive call

Write the evaluation equality for the transpose child and for each addition child, and locate the term each equality rewrites.
:::

## C03-WORKSHOP · Mirror a mobile twice
%%%
tag := "C03-WORKSHOP"
%%%

```lean -show
namespace Workshop
```

```lean
inductive Mobile where
  | weight (mass : Nat)
  | fork (left right : Mobile)

def mirror : Mobile → Mobile
  | .weight n => .weight n
  | .fork l r => .fork (mirror r) (mirror l)

abbrev MirrorInvolution :=
  ∀ (m : Mobile), mirror (mirror m) = m

example : mirror (.fork (.weight 1) (.fork (.weight 2) (.weight 3))) =
    .fork (.fork (.weight 3) (.weight 2)) (.weight 1) := rfl
```

```lean -show
end Workshop

open Chapter03.Workshop (Mobile mirror)
```

A hanging mobile is a weight or a pair of mobiles. Keep the supplied Mobile and mirror definitions. Edit only the proof of mirrorMirror to show that mirroring twice restores every mobile. In the pair case, identify which child each hypothesis concerns.

Try `rfl` on the initial goal. Lean cannot reduce `mirror (mirror m)` while the constructor of m is unknown. Which constructors must your proof cover?

If you have a solution from an earlier version, copy the new starter to a fresh filename and transfer the proof after `:= by`. The definitions above come from `Chapter03.Workshop`.

```
cp -n exercises/03/C03-WORKSHOP.lean My03Workshop.lean
python3 check_exercise.py C03-WORKSHOP My03Workshop.lean
```

On the first check, read `unsolved goals` and the target to the right of `⊢`. [Solution](chapter-03/index.html#sol-C03-WORKSHOP)

:::disclosure
Hint 1 · Split by the mobile's structure

Split by the recursive structure of the mobile.
:::

:::disclosure
Hint 2 · Unfold the fork case

In the fork branch unfold mirror twice. Rewrite both children.
:::

# Looking ahead
%%%
tag := "ch03-s3"
%%%

`rebuild` puts every node back where it was, so it optimizes nothing. Chapter 4 adds an optimizing rewrite that really changes the tree: it removes pairs of consecutive transposes. The same induction proves that the new tree returns the same matrix or shape error, and separate structural checks confirm that the intended nodes are gone.

# Solutions
%%%
tag := "ch03-solutions"
number := false
%%%

## C03-PROBE
%%%
tag := "sol-C03-PROBE"
%%%

With a zero 3×2 matrix for y, the rebuild returns the unchanged left transpose, while the duplicate doubles it. With a 2×2 matrix for y, only the correct rebuild returns `shapeMismatch (3, 2) (2, 2)`.

```lean -keep
def sameShapeY : Matrix := ⟨3, 2, fun _ _ => 0⟩
def badShapeY : Matrix := ⟨2, 2, fun _ _ => 0⟩

def sameShapePrediction : Observation × Observation :=
  (.ok ((3, 2), [[-2, 1], [-1, 2], [0, 3]]),
   .ok ((3, 2), [[-4, 2], [-2, 4], [0, 6]]))

def badShapePrediction : Observation × Observation :=
  (.error (.shapeMismatch (3, 2) (2, 2)),
   .ok ((3, 2), [[-4, 2], [-2, 4], [0, 6]]))
```

## C03-WRAP
%%%
tag := "sol-C03-WRAP"
%%%

At a variable, apply Chapter 1’s `transpose_twice` to the matrix returned by the environment. Use the child hypothesis at an existing transpose and both child hypotheses at an addition. The transformation leaves literals unchanged.

```lean -keep
theorem eval_wrap (ρ : Env) (e : Expr) : eval ρ (wrapVariables e) = eval ρ e := by
  induction e with
  | lit m => rfl
  | var name =>
    change Except.ok (transpose (transpose (ρ name))) = Except.ok (ρ name)
    rw [transpose_twice]
  | trans child ih =>
    simp only [wrapVariables, eval]
    rw [ih]
  | add left right ihLeft ihRight =>
    simp only [wrapVariables, eval]
    rw [ihLeft, ihRight]
```

## C03-WORKSHOP
%%%
tag := "sol-C03-WORKSHOP"
%%%

Induction on m gives a weight case that `rfl` closes and a fork case where the two hypotheses finish the goal after mirror is unfolded.

```lean -keep
theorem mirrorMirror (m : Mobile) : mirror (mirror m) = m := by
  induction m with
  | weight n => rfl
  | fork l r hl hr => simp [mirror, hl, hr]
```

```lean -show
end Chapter03
```
