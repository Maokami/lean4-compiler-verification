import VersoManual
import ToyJaxBook.Disclosure

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "0. A Lean 4 Toolkit: Defining and Proving" =>
%%%
tag := "ch00"
file := "chapter-00"
number := false
%%%

:::chapterGuide
*In this chapter.* Write small definitions in Lean, state their properties, and prove those properties in a few lines that Lean checks.

*Prerequisites.* None. Reading the preface first helps, because it shows how to run the code.

*Next.* Chapter 1 uses these tools to define matrices, expressions and the value of an expression.
:::

*Lean 4* · [The Lean file of this chapter](lean/Ch00.html) · [All Lean sources](lean/index.html) · Module `Chapter00` · 6 exercises (`C00-EVAL`–`C00-APPLY`)

:::keyTerms
Term :: Symbol / Lean :: Meaning :: First use
Shape :: $`(r, c)`, `Shape` :: Pair `Nat × Nat` recording row and column counts :: §0.2
Proposition :: `P : Prop` :: Logical claim checked at compile time whose values are proof terms :: §0.4
Goal & context :: `h : P ⊢ Q` :: Assumptions above `⊢` and remaining proof obligation below `⊢` :: §0.4
Tactic :: `rfl`, `rw`, `simp`, `omega` :: Proof step after `by` that transforms or closes the active goal :: §0.4–0.8
:::

The chapters that follow make claims such as “deleting two transposes never changes the value of an expression”. A claim of this kind speaks about every expression and every input, so running a program on examples can support it but never settle it. We need a language in which the claim can be written down exactly, and a checker that accepts a proof of it only when the proof is correct. Lean 4 is both.

:::figureDiagram "ch00-eval-vs-proof"
Testing one input with `#eval` versus proving a universal property across every input with `theorem` and tactics.
:::

:::table +header
*
  * Aspect
  * Single-input computation (`#eval`)
  * Universal proof (`theorem`)
*
  * Inputs covered
  * Exactly the concrete argument written in the command
  * Every possible value of the quantified types (infinitely many shapes or lists)
*
  * How Lean checks it
  * Evaluates the expression to a value and prints the result
  * Verifies that the tactic script builds a kernel-valid proof term for the proposition
*
  * Failure mode caught
  * Immediate concrete bug or counterexample on a chosen test case
  * Edge-case bugs on untested shapes (such as `0×3` or arbitrary list tails)
*
  * Role in compiler verification
  * Sanity-checking definitions and exhibiting counterexamples
  * Certifying that an optimization or compiler pass is sound on all programs
:::

*What do we need in order to write a definition and have Lean check its properties?*

This chapter collects the answer in eight tools, introduced one section at a time. Every example uses the shapes of matrices, written as pairs (rows, columns), and lists of shapes. Matrices themselves wait until Chapter 1, so that this chapter can concentrate on Lean.

```lean -show
namespace Chapter00
```

# 0.1. Running Lean
%%%
tag := "ch00-running"
%%%

The [preface](preface/index.html#preface-setup) describes three ways to run Lean: an online editor, a local installation with the practice files, and GitHub Codespaces. All the code of this chapter is in the file `Chapter00/Core.lean` of the practice folder, and it needs nothing but Lean, so the online editor runs it as well.

Lean reads a file from top to bottom. Some lines define things, some state and prove theorems, and some ask Lean a question. The question `#eval` asks Lean to compute the value of an expression. In this book, the answer that Lean prints appears in a box under the code, exactly as Lean produced it when the book was built.

```lean (name := firstEval)
#eval 2 * 3 + 1
```

```leanOutput firstEval
7
```

In an editor, the answer appears in the panel next to the code, called the infoview, when the cursor is on the line of `#eval`. Error messages appear in the same place, attached to the line that caused them. A file that Lean accepts shows no errors; the rest of this chapter is about writing files that Lean accepts.

# 0.2. Values, types and functions
%%%
tag := "ch00-values"
%%%

Every value in Lean has a type, and Lean refuses an expression whose parts have types that do not fit together. `#check` shows the type of an expression without computing it. The natural numbers 0, 1, 2 and so on have the type `Nat`. A pair of two natural numbers has the type `Nat × Nat`, read “`Nat` times `Nat`”.

```lean (name := pairCheck)
#check (2, 3)
```

```leanOutput pairCheck
(2, 3) : Nat × Nat
```

The shape of a matrix with $`r` rows and $`c` columns is the pair $`(r, c)`. The matrix $`A` of Chapter 1 has two rows and three columns, so its shape is $`(2, 3)`. We give this type a name of its own. `abbrev` introduces a new name for an existing type, and Lean treats the two names as the same.

```lean
abbrev Shape := Nat × Nat
```

Transposing a matrix exchanges its rows and its columns, so it exchanges the two numbers of the shape. We define this exchange as a function. `def` gives a name to a value; here the value is a function with one argument `s` of type `Shape`, and its result also has type `Shape`. The components of a pair are read with `.1` and `.2`, so `(s.2, s.1)` is the pair with its components exchanged. A second function counts the entries of a matrix of the given shape.

*Definition 0.1 (Shapes, swapping and entries).* A shape is a pair $`(r, c)` of natural numbers. Swapping the shape $`(r, c)` gives $`(c, r)`, and a matrix of shape $`(r, c)` has $`r·c` entries.

```lean
def swapShape (s : Shape) : Shape := (s.2, s.1)
```

```lean
def entries (s : Shape) : Nat := s.1 * s.2
```

A function is applied by writing its argument after it, separated by a space, without parentheses around the argument: `swapShape (2, 3)` applies `swapShape` to the pair `(2, 3)`. The parentheses here belong to the pair, not to the application. Lean computes each result by replacing the argument in the definition.

```lean (name := swapEval)
#eval swapShape (2, 3)
#eval entries (2, 3)
#check swapShape
```

```leanOutput swapEval
(3, 2)
```

```leanOutput swapEval
6
```

```leanOutput swapEval
Chapter00.swapShape (s : Shape) : Shape
```

The third answer is the type of `swapShape` itself: a function that takes a shape `s` and returns a shape. The prefix `Chapter00.` is the namespace of this chapter. Each chapter puts its definitions into a namespace of its own, so that two chapters can use the same name for different things.

# 0.3. Structures and inductive types
%%%
tag := "ch00-types"
%%%

A pair has two components without names. When the components mean different things, a structure is clearer. The structure `Input` below describes an input of a program: a name, which is a string, and a shape. The line `deriving Repr` asks Lean to produce a way of printing values of the new type, so that `#eval` can show them.

```lean
structure Input where
  name : String
  shape : Shape
deriving Repr
```

A value of a structure is written with angle brackets, listing the fields in order. This form is called the anonymous constructor. The input named `"x"` with shape `(2, 3)` is the following value, and its fields are read with a dot, as in `inputX.shape`.

```lean
def inputX : Input := ⟨"x", (2, 3)⟩
```

```lean (name := inputEval)
#eval inputX
#eval inputX.shape
```

```leanOutput inputEval
{ name := "x", shape := (2, 3) }
```

```leanOutput inputEval
(2, 3)
```

A structure holds all of its fields at once. An inductive type instead offers several alternatives, and a value is exactly one of them. Each alternative is a constructor. A shape is wide when it has fewer rows than columns, tall when it has more, and square otherwise, so the orientation of a shape has three constructors.

```lean
inductive Orientation where
  | wide
  | tall
  | square
deriving Repr
```

The function `orientation` decides which constructor applies. `if … then … else` chooses between two results according to a condition, and a nested `if` makes a third case. The type of the result is known to be `Orientation`, so `.wide` is short for `Orientation.wide`.

```lean
def orientation (s : Shape) : Orientation :=
  if s.1 < s.2 then .wide
  else if s.2 < s.1 then .tall
  else .square
```

```lean (name := orientationEval)
#eval orientation (2, 3)
#eval orientation (swapShape (2, 3))
```

```leanOutput orientationEval
Chapter00.Orientation.wide
```

```leanOutput orientationEval
Chapter00.Orientation.tall
```

Lists are an inductive type too. A list of shapes is either the empty list `[]` or a first shape `s` in front of a shorter list `rest`, written `s :: rest`. The notation `[(2, 3), (3, 1)]` is short for `(2, 3) :: (3, 1) :: []`. A function on lists can therefore be defined by pattern matching: one line for each constructor, where the line for `s :: rest` may call the function again on `rest`. The function `entryCounts` replaces each shape in a list by its number of entries.

```lean
def entryCounts : List Shape → List Nat
  | [] => []
  | s :: rest => entries s :: entryCounts rest
```

```lean (name := countsEval)
#eval entryCounts [(2, 3), (3, 1)]
```

```leanOutput countsEval
[6, 3]
```

The recursive call is on `rest`, which is shorter than `s :: rest`, so every call ends. Lean checks this for itself and rejects a recursive definition whose calls it cannot show to end. Calls on a part of the argument, as here, are the simplest case and are accepted without further help.

Applying a function to every element of a list is common enough that the library provides it: `l.map entries` is the list that `entryCounts l` builds. `List.sum` adds the numbers of a list. With these two library functions we define the total number of entries of a list of shapes in one line.

*Definition 0.3 (Total entries).* The total number of entries of a list of shapes is the sum of the numbers of entries of its shapes.

```lean
def totalEntries (l : List Shape) : Nat := (l.map entries).sum
```

```lean (name := totalEval)
#eval totalEntries [(2, 3), (3, 1)]
```

```leanOutput totalEval
9
```

# 0.4. Propositions and proofs
%%%
tag := "ch00-propositions"
%%%

`#eval` checks one value. A theorem says something about all values at once, and Lean accepts it only together with a proof. A statement that may be proved is called a proposition. `swapShape (2, 3) = (3, 2)` is a proposition, and so is `∀ s : Shape, swapShape (swapShape s) = s`. A proposition is a type of its own, and its proofs are the values of that type, so a theorem is a definition whose value is a proof.

The command `theorem` names a proposition and proves it. The proposition comes after the colon, and the proof after `:=`. The word `by` starts a proof written as a sequence of tactics. A tactic is one step of a proof: it changes what remains to be proved, and the proof is complete when nothing remains. The tactic `rfl` proves an equation whose two sides compute to the same value.

```lean
theorem swap_23 : swapShape (2, 3) = (3, 2) := by
  rfl
```

What remains to be proved at a given point is called the goal. With the cursor after `by`, the infoview shows the goal of `swap_23` as `⊢ swapShape (2, 3) = (3, 2)`. The symbol `⊢` separates what we may assume, written above it, from what we must prove. Here there is nothing to assume. Both sides compute to `(3, 2)`, so `rfl` closes the goal.

Swapping twice gives back the shape we started from. The statement now speaks about every shape `s`, and we write `s` as an argument of the theorem. Inside the proof, `s` is one fixed but unknown shape.

*Theorem 0.2 (Swapping twice).* For every shape $`s`, swapping $`s` twice gives $`s`.

*Proof on paper.* Write $`s=(r, c)`. Swapping once gives $`(c, r)`, and swapping again gives $`(r, c)`.

```lean
theorem swapShape_swapShape (s : Shape) : swapShape (swapShape s) = s := by
  cases s
  rfl
```

The paper proof starts by writing $`s` as a pair of two numbers. The tactic `cases s` takes the same step: since `s` is a pair, it can only be built from two components, and `cases` replaces `s` by a pair of two new names. The table shows the goal before and after this step.

:::table +header
*
  * Point in the proof
  * Assumptions
  * Goal
*
  * After `by`
  * `s : Shape`
  * `swapShape (swapShape s) = s`
*
  * After `cases s`
  * `fst snd : Nat`
  * `swapShape (swapShape (fst, snd)) = (fst, snd)`
:::

After `cases s`, the left side computes to `(fst, snd)`, which is the right side, and `rfl` closes the goal. Lean also accepts `rfl` without `cases s`, because it treats a pair as equal to the pair of its own two components. We keep `cases s` because the same step is needed in Chapter 1, where the value that we take apart is a matrix.

# 0.5. Rewriting with equations
%%%
tag := "ch00-rewriting"
%%%

A proved equation can be used to prove more. The tactic `rw [h]` takes an equation `h` whose left side is $`a` and whose right side is $`b`, and replaces each occurrence of $`a` in the goal by $`b`. After rewriting, `rw` tries `rfl` itself, so a goal whose two sides have become identical is closed at once.

The next theorem applies Theorem 0.2 inside `entries`. Rewriting with `swapShape_swapShape` turns the left side `entries (swapShape (swapShape s))` into `entries s`, and the goal `entries s = entries s` is closed by the `rfl` that `rw` tries.

```lean
theorem entries_swap_twice (s : Shape) :
    entries (swapShape (swapShape s)) = entries s := by
  rw [swapShape_swapShape]
```

`rw` can also rewrite with a definition: `rw [entries]` replaces `entries s` by `s.1 * s.2`. Library theorems are equations too. `Nat.mul_comm` says that $`a·b=b·a` for all natural numbers $`a` and $`b`. An equation with variables, such as a definition or `Nat.mul_comm`, is used for one choice of its variables at a time: `rw` fixes the variables at the first match in the goal and replaces only the occurrences that agree with that choice. Swapping a shape does not change its number of entries, and we prove this by unfolding `entries` on both sides and exchanging the factors on the left. In the goal `entries (swapShape s) = entries s`, the first `entries` in the list unfolds `entries (swapShape s)` and the second unfolds `entries s`.

```lean
theorem entries_swap (s : Shape) : entries (swapShape s) = entries s := by
  rw [entries, entries, Nat.mul_comm]
  rfl
```

The proof needs a second line, and the reason shows the limit of `rw`. After the three rewrites, the goal is the following.

```
(swapShape s).snd * (swapShape s).fst = s.fst * s.snd
```

The two sides are equal, because `(swapShape s).snd` computes to `s.fst` and `(swapShape s).fst` computes to `s.snd`. But they are not written the same way. The `rfl` that `rw` tries at the end only accepts sides that are the same once abbreviations are expanded, and it does not unfold a definition such as `swapShape`. The tactic `rfl` on its own line unfolds definitions and computes, so it closes the goal.

Two more remarks keep `rw` predictable. First, `rw` rewrites from left to right; `rw [← h]` rewrites from right to left. Second, `rw` needs to find the left side of the equation in the goal as it is written. If the goal says `swapShape (swapShape s)` but the equation starts with `entries`, there is nothing to rewrite, and Lean reports that it did not find the pattern.

# 0.6. Backward and forward proofs
%%%
tag := "ch00-backward-forward"
%%%

A proof can work backward from the goal or forward from the assumptions. Working backward, we ask which theorem would give the goal and what that theorem still needs. Working forward, we derive new facts from the assumptions until one of them is the goal.

The arrow `→` between propositions means “implies”. A proof of $`P→Q` is a function that turns a proof of $`P` into a proof of $`Q`. The tactic `intro h` takes such an assumption into the context under the name `h`, and the goal becomes $`Q`. The tactic `exact e` closes the goal with a proof `e` of exactly the goal. The tactic `apply t` uses a theorem `t` whose conclusion matches the goal and leaves the assumptions of `t` as new goals.

The library theorem `Nat.mul_pos` says that a product of two positive natural numbers is positive: from `0 < m` and `0 < n` it gives `0 < m * n`. A shape with at least one row and at least one column therefore has at least one entry. We prove this backward.

```lean
theorem entries_pos {s : Shape} : 0 < s.1 → 0 < s.2 → 0 < entries s := by
  intro h₁ h₂
  apply Nat.mul_pos
  exact h₁
  exact h₂
```

The braces around `s : Shape` make `s` an implicit argument: whoever uses the theorem does not write `s`, because Lean finds it from the other arguments. The goals change as follows.

:::table +header
*
  * After the step
  * Assumptions
  * Goals
*
  * `intro h₁ h₂`
  * `h₁ : 0 < s.fst`, `h₂ : 0 < s.snd`
  * `0 < entries s`
*
  * `apply Nat.mul_pos`
  * the same
  * `0 < s.fst` and `0 < s.snd`
*
  * `exact h₁`, `exact h₂`
  * the same
  * none
:::

`apply Nat.mul_pos` accepts the goal `0 < entries s` even though the goal does not mention a product: Lean unfolds `entries s` to `s.1 * s.2` when it matches the goal against the conclusion of `Nat.mul_pos`. The theorem has two assumptions, so two goals remain, and `exact` closes each with the assumption that says exactly that.

The forward style uses `have`. The line `have h : P := e` proves the proposition `P` by `e` and adds it to the context under the name `h`. The next proof first derives the positivity of `entries s` from the theorem we just proved, and then turns the goal into that fact with `entries_swap`.

```lean
theorem entries_swap_pos {s : Shape} (h₁ : 0 < s.1) (h₂ : 0 < s.2) :
    0 < entries (swapShape s) := by
  have h : 0 < entries s := entries_pos h₁ h₂
  rw [entries_swap]
  exact h
```

The expression `entries_pos h₁ h₂` uses a theorem as a function. `entries_pos` turns proofs of `0 < s.1` and `0 < s.2` into a proof of `0 < entries s`, and we give it the two proofs as arguments, in the order of the arrows.

# 0.7. Logical connectives
%%%
tag := "ch00-connectives"
%%%

Propositions are combined with five connectives: “and” `∧`, “or” `∨`, “there exists” `∃`, “not” `¬` and “if and only if” `↔`. For each one there is a way to prove it and a way to use it when it is an assumption. The table lists them; the examples below use each row once.

:::table +header
*
  * Connective
  * To prove it
  * To use an assumption `h`
*
  * `P ∧ Q`
  * `constructor`, then prove `P` and `Q`
  * `obtain ⟨hp, hq⟩ := h`
*
  * `P ∨ Q`
  * `exact Or.inl hp` or `exact Or.inr hq`
  * `cases h with`, one case for each side
*
  * `∃ x, P x`
  * `exact ⟨w, hw⟩` with a witness `w`
  * `obtain ⟨x, hx⟩ := h`
*
  * `¬ P`
  * `intro hp`, then prove `False`
  * apply `h` to a proof of `P`
*
  * `P ↔ Q`
  * `constructor`, then prove `P → Q` and `Q → P`
  * `h.mp` and `h.mpr`
:::

To have a proposition about shapes to work with, we call a shape square when it has as many rows as columns. `IsSquare` is a definition whose value is a proposition, not a number.

```lean
def IsSquare (s : Shape) : Prop := s.1 = s.2
```

`constructor` splits a goal `P ∧ Q` into the two goals `P` and `Q`. The dots `·` mark the proof of each goal. An existential statement is proved by giving a witness together with a proof that the witness has the property; the anonymous constructor `⟨(2, 3), rfl, by decide⟩` gives the witness `(2, 3)` and proofs of both parts of the conjunction. The tactic `decide` settles a statement about particular numbers, such as `2 < 3`, by computing.

```lean
theorem facts_23 : swapShape (2, 3) = (3, 2) ∧ entries (2, 3) = 6 := by
  constructor
  · rfl
  · rfl
```

```lean
theorem six_entries : ∃ s : Shape, entries s = 6 ∧ s.1 < s.2 := by
  exact ⟨(2, 3), rfl, by decide⟩
```

When an existential statement is an assumption, `obtain` gives names to its witness and to the proof about the witness. The next theorem says that a number of entries that some shape has is also the number of entries of some other shape, namely the swapped one.

```lean
theorem swapped_entries {n : Nat} (h : ∃ s : Shape, entries s = n) :
    ∃ t : Shape, entries t = n := by
  obtain ⟨s, hs⟩ := h
  exact ⟨swapShape s, by rw [entries_swap]; exact hs⟩
```

A disjunction in an assumption is used by cases: if either side holds, we must show the goal in both situations. `cases h with` names the two cases after the constructors `inl` (the left side holds) and `inr` (the right side holds). A shape with no rows or no columns has no entries.

```lean
theorem entries_zero {s : Shape} (h : s.1 = 0 ∨ s.2 = 0) : entries s = 0 := by
  cases h with
  | inl h₁ => rw [entries, h₁, Nat.zero_mul]
  | inr h₂ => rw [entries, h₂, Nat.mul_zero]
```

The negation `¬ P` means `P → False`: assuming `P` leads to a contradiction. To prove that the shape `(2, 3)` is not square, we assume `h : IsSquare (2, 3)`, which says `2 = 3`. `cases h` looks at how this equation could have been built; an equation between two different numbers cannot be built at all, so no case remains and the goal is closed.

```lean
theorem not_square_23 : ¬ IsSquare (2, 3) := by
  intro h
  cases h
```

Finally, `↔` is proved as two implications. Swapping a shape exchanges the two sides of the equation that `IsSquare` states, so each direction is the symmetry of equality, `h.symm`.

```lean
theorem isSquare_swap (s : Shape) : IsSquare (swapShape s) ↔ IsSquare s := by
  constructor
  · intro h
    exact h.symm
  · intro h
    exact h.symm
```

# 0.8. Automation: simp, omega and decide
%%%
tag := "ch00-automation"
%%%

The tactics so far take one small step each. Three tactics take many steps at once. `simp` rewrites the goal repeatedly with a large collection of library equations, the simp set, together with the equations we list in brackets. `omega` proves goals made of linear arithmetic over the natural numbers and the integers: sums, multiplication by fixed numbers, `<`, `≤`, `=` and the connectives. `decide` computes the truth of a statement whose answer can be decided by a finite calculation.

The total number of entries of two lists put together is the sum of their totals. On paper this is two facts about lists: mapping over $`l_1 \mathbin{++} l_2` gives the map of $`l_1` followed by the map of $`l_2`, and the sum of a concatenation is the sum of the sums.

:::annotatedFormula
$`l_1,\, l_2 : \mathrm{List}\ \mathrm{Shape} \;\vdash\; \mathrm{totalEntries}\ (l_1 \mathbin{+\!+} l_2) \;=\; \mathrm{totalEntries}\ l_1 + \mathrm{totalEntries}\ l_2`

*Context (`l₁ l₂ : List Shape`)*: arbitrary lists of shapes above `⊢`, so finite evaluation with `#eval` or `decide` cannot test every pair.

*Left side (`totalEntries (l₁ ++ l₂)`)*: unfolds to `((l₁ ++ l₂).map entries).sum`, which pattern-matches on the unknown head of `l₁` and therefore does not reduce by `rfl` alone.

*Equational bridge (`List.map_append`, `List.sum_append`)*: library simp lemmas push `map` and `sum` across `++` to match the right side.
:::

*Proof strategy.* Unfold `totalEntries` so the goal is stated purely in terms of `List.map` and `List.sum` over `l₁ ++ l₂`. Because `++` is defined by recursion on its left argument `l₁`, definitional reduction (`rfl`) is blocked when `l₁` is a variable (just as `l ++ [] = l` fails by `rfl`, whereas `[] ++ l = l` computes immediately!). Rewriting with `List.map_append` and `List.sum_append` via `simp` (or `simp only`) distributes both operations across concatenation in one step.

*Theorem 0.4 (Entries of a concatenation).* For all lists of shapes $`l_1` and $`l_2`, the total number of entries of $`l_1 \mathbin{++} l_2` is the total of $`l_1` plus the total of $`l_2`.

```lean
theorem totalEntries_append (l₁ l₂ : List Shape) :
    totalEntries (l₁ ++ l₂) = totalEntries l₁ + totalEntries l₂ := by
  simp [totalEntries]
```

`simp [totalEntries]` unfolds the definition and then finds the two facts in the simp set. The same proof can name them: `simp only [...]` uses only the listed equations. The library calls the two facts `List.map_append` and `List.sum_append`.

```lean
example (l₁ l₂ : List Shape) :
    totalEntries (l₁ ++ l₂) = totalEntries l₁ + totalEntries l₂ := by
  simp only [totalEntries, List.map_append, List.sum_append]
```

`example` states and proves a proposition without giving it a name, which suits a proof shown only for illustration. The two proofs prove the same statement in different ways. The first is shorter, but what it does depends on the simp set, which can change when the library changes. The second says exactly which equations it uses, and it keeps working as long as those equations exist. Later chapters prefer `simp only` in proofs that you are meant to read.

`omega` works after the definitions are unfolded. `simp only [entries]` turns `entries (2, n)` into `2 * n`, and `omega` proves `2 * n = n + n`. It can also combine assumptions: from `s.1 ≤ 2` and `s.2 ≤ 3` it concludes `s.1 + s.2 ≤ 5`. It cannot prove facts about the product of two unknowns, such as `s.1 * s.2`, because they are not linear.

```lean
example (n : Nat) : entries (2, n) = n + n := by
  simp only [entries]
  omega
```

```lean
example (s : Shape) (h₁ : s.1 ≤ 2) (h₂ : s.2 ≤ 3) : s.1 + s.2 ≤ 5 := by
  omega
```

`decide` proves a statement when Lean finds a decision procedure for it, a computation that answers true or false, and that computation answers true. An equation between natural numbers has one, so `decide` computes both sides of `totalEntries [(2, 3), (3, 1)] = 9` and checks that they agree. A statement about every value of a finite type, such as every `Bool`, can have one too. For a statement about every shape Lean finds none on its own, since there are infinitely many shapes, and `decide` fails.

```lean
example : totalEntries [(2, 3), (3, 1)] = 9 := by
  decide
```

These three tactics do not make the earlier ones unnecessary. When an automatic tactic fails, its message seldom says why, and the way forward is to take the step by hand with `rw`, `apply` or `cases` and look at the goal that remains.

```lean -show
end Chapter00
```

# Summary
%%%
tag := "ch00-summary"
%%%

The numbered definitions and theorems of this chapter:

:::table +header
*
  * Number
  * Statement
  * Lean name
*
  * Definition 0.1
  * Shapes, swapping a shape, number of entries
  * `Shape`, `swapShape`, `entries`
*
  * Theorem 0.2
  * Swapping twice gives back the shape.
  * `swapShape_swapShape`
*
  * Definition 0.3
  * Total entries of a list of shapes
  * `totalEntries`
*
  * Theorem 0.4
  * The total of a concatenation is the sum of the totals.
  * `totalEntries_append`
:::

The Lean constructs introduced in this chapter, in the order of the sections:

:::table +header
*
  * Construct
  * What it does
*
  * `def`, `#eval`, `#check`
  * Name a value; compute a value; show a type.
*
  * `structure`, anonymous constructor `⟨…⟩`
  * Bundle named fields; write a value of a structure.
*
  * `inductive`, pattern matching
  * Declare alternatives (constructors); define a function one constructor at a time.
*
  * `theorem`, `by`, `rfl`
  * State and prove a proposition; close an equation whose sides compute to the same value.
*
  * `rw`
  * Replace the left side of an equation by its right side in the goal.
*
  * `intro`, `apply`, `exact`, `have`
  * Assume; reduce the goal to the assumptions of a theorem; close the goal; add a proved fact.
*
  * `constructor`, `obtain`, `cases`
  * Prove `∧` and `↔`; take apart `∧` and `∃`; split `∨` and other inductive values.
*
  * `simp`, `simp only`, `omega`, `decide`
  * Rewrite with many equations or with a listed few; prove linear arithmetic; compute the truth of a statement that Lean can decide.
:::

::::proofExercise "Board exercise — Why rfl closes [] ++ l but gets stuck on l ++ []"
For an unknown shape list `l : List Shape`, explain on paper why `totalEntries ([] ++ l) = totalEntries l` closes by `rfl` alone, whereas `totalEntries (l ++ []) = totalEntries l` rejects `rfl` and requires `rw [List.append_nil]` or `simp`.

1. List concatenation `a ++ b` is defined by pattern matching on its *first* argument `a`: `[] ++ b` reduces immediately to `b` even when `b` is an unknown variable `l`.
2. Therefore `totalEntries ([] ++ l)` reduces definitionally to `totalEntries l`, and `rfl` sees identical terms on both sides.
3. By contrast, `l ++ []` has the variable `l` in the pattern-matched position, so Lean cannot choose between the `[]` clause and the `head :: tail` clause without induction (packaged in the library theorem `List.append_nil : l ++ [] = l`). Chapter 10 meets this exact distinction again when aligning `compile e ++ []` with `compile e` in backward simulation!
::::

# Further reading
%%%
tag := "ch00-further"
%%%

* David Thrane Christiansen, [_Functional Programming in Lean_](https://lean-lang.org/functional_programming_in_lean/). Structures, inductive types and pattern matching, at length.
* Jeremy Avigad, Leonardo de Moura, Soonho Kong and Sebastian Ullrich, [_Theorem Proving in Lean 4_](https://lean-lang.org/theorem_proving_in_lean4/), the chapters on propositions and proofs, quantifiers and tactics.

# Exercises
%%%
tag := "ch00-exercises"
number := false
%%%

The Lean part of each problem fills in the `sorry` of a starter file. Copy the starter file under a new name, edit the copy, and run the check command. An unchanged starter file fails because of `sorry`; a correct answer prints a line that ends with PASS. The two lines below enter the practice folder and build it once; each problem then gives its own copy and check lines.

```
cd pilot
lake build
```

`cp -n` does not overwrite an existing file. In PowerShell, replace the copy line with `Copy-Item source destination` and use a new file name.

## C00-EVAL · Predicting outputs ★
%%%
tag := "C00-EVAL"
%%%

Compute three values on paper before Lean computes them: the value of `swapShape (entries (2, 3), 4)`, the value of `totalEntries [(2, 3), swapShape (2, 3), (1, 1)]` and the value of `entryCounts [(3, 1), (0, 5)]`. Write them in `eval₁`, `eval₂` and `eval₃`, and prove the three theorems `eval₁_check`, `eval₂_check` and `eval₃_check`, which say that Lean's values equal yours.

```
cp -n exercises/00/C00-EVAL.lean MyC00Eval.lean
python3 check_exercise.py C00-EVAL MyC00Eval.lean
```

Hint: compute the innermost application first, and remember that a shape with no rows has no entries.

[Solution ↓](chapter-00/index.html#sol-C00-EVAL)

## C00-RFL · Which equations does rfl close? ★
%%%
tag := "C00-RFL"
%%%

The starter file states four equations: (a) `swapShape (swapShape (2, 3)) = (2, 3)`, (b) `totalEntries ([] ++ l) = totalEntries l`, (c) `totalEntries (l ++ []) = totalEntries l` and (d) `entries (swapShape s) = entries s`. For each, decide on paper whether `rfl` alone closes it, and write the four answers in order in the list `closesByRfl`. Then prove all four, using `rfl` where it works and the tools of the chapter where it does not.

```
cp -n exercises/00/C00-RFL.lean MyC00Rfl.lean
python3 check_exercise.py C00-RFL MyC00Rfl.lean
```

Hint: the library defines `l₁ ++ l₂` by pattern matching on `l₁`, so only one of (b) and (c) computes without knowing `l`.

[Solution ↓](chapter-00/index.html#sol-C00-RFL)

## C00-LOGIC · And and exists ★★
%%%
tag := "C00-LOGIC"
%%%

Prove three propositions: `logic₁`, a conjunction about the shape `(2, 3)`; `logic₂`, that some square shape has nine entries; and `logic₃`, that a shape obtained by swapping a square shape is square.

```
cp -n exercises/00/C00-LOGIC.lean MyC00Logic.lean
python3 check_exercise.py C00-LOGIC MyC00Logic.lean
```

Hint: in `logic₃`, take the assumption apart with `obtain`, rewrite the goal with the equation for `s`, and use `isSquare_swap`.

[Solution ↓](chapter-00/index.html#sol-C00-LOGIC)

## C00-OMEGA · Counting with omega ★
%%%
tag := "C00-OMEGA"
%%%

Prove `omega₁`, that a shape with two columns and $`n` rows has $`n+n` entries; `omega₂`, that a shape whose columns exceed its rows by at least two is wide; and `omega₃`, that the shapes `(1, n)` and `(n, 1)` have $`2n` entries in total.

```
cp -n exercises/00/C00-OMEGA.lean MyC00Omega.lean
python3 check_exercise.py C00-OMEGA MyC00Omega.lean
```

Hint: `omega` does not unfold `entries` or `totalEntries`; unfold them with `simp` first.

[Solution ↓](chapter-00/index.html#sol-C00-OMEGA)

# Homework
%%%
tag := "ch00-homework"
number := false
%%%

The homework problems use the same routine.

## C00-APPLY · Two backward proofs ★★
%%%
tag := "C00-APPLY"
%%%

Prove `apply₁`, that swapping a square shape gives a square shape, without using `isSquare_swap`; and `apply₂`, that the list `[s, swapShape s]` has at least one entry when `s` has at least one row and one column. Write both proofs backward, starting each from the goal.

```
cp -n exercises/00/C00-APPLY.lean MyC00Apply.lean
python3 check_exercise.py C00-APPLY MyC00Apply.lean
```

Hint: `Eq.symm` turns a proof of $`a=b` into a proof of $`b=a`, and the library theorem `Nat.add_pos_left` gives `0 < m + n` from `0 < m`.

[Solution ↓](chapter-00/index.html#sol-C00-APPLY)

## C00-SIMP · Choosing the simp only list ★★
%%%
tag := "C00-SIMP"
%%%

Prove `simp₁`, that appending the shape `(2, 3)` adds `entries (2, 3)` to the total, and `simp₂`, that the list `[s, swapShape s]` has twice the entries of `s`, written `entries s + entries s`. Use only `simp only`, and list exactly the equations that each proof needs.

```
cp -n exercises/00/C00-SIMP.lean MyC00Simp.lean
python3 check_exercise.py C00-SIMP MyC00Simp.lean
```

Hint: the library names the equations for lists after the operation and the constructor, as in `List.map_cons`, `List.map_nil`, `List.sum_cons` and `List.sum_nil`; one equation of this chapter is needed as well.

[Solution ↓](chapter-00/index.html#sol-C00-SIMP)

# Solutions
%%%
tag := "ch00-solutions"
number := false
%%%

```lean -show
namespace Chapter00
```

## C00-EVAL
%%%
tag := "sol-C00-EVAL"
%%%

`entries (2, 3)` is $`2·3=6`, so the first value swaps `(6, 4)` into `(4, 6)`. The second list has the shapes `(2, 3)`, `(3, 2)` and `(1, 1)`, with $`6+6+1=13` entries. The third list replaces `(3, 1)` by 3 and `(0, 5)` by 0. All three checks are equations between closed values, so `rfl` proves them.

```lean -keep
def eval₁ : Shape := (4, 6)

def eval₂ : Nat := 13

def eval₃ : List Nat := [3, 0]

theorem eval₁_check : swapShape (entries (2, 3), 4) = eval₁ := rfl

theorem eval₂_check : totalEntries [(2, 3), swapShape (2, 3), (1, 1)] = eval₂ := rfl

theorem eval₃_check : entryCounts [(3, 1), (0, 5)] = eval₃ := rfl
```

## C00-RFL
%%%
tag := "sol-C00-RFL"
%%%

(a) contains no unknowns, so both sides compute to `(2, 3)`. (b) holds by computation, because `[] ++ l` computes to `l` by the first line of the definition of `++`. (c) does not: `l ++ []` is stuck until `l` is known, and the library theorem `List.append_nil` is needed. (d) needs the commutativity of multiplication for unknown numbers, which is the theorem `entries_swap`. The answer is therefore `[true, true, false, false]`.

```lean -keep
def closesByRfl : List Bool := [true, true, false, false]

theorem rfl_a : swapShape (swapShape (2, 3)) = (2, 3) := by
  rfl

theorem rfl_b (l : List Shape) : totalEntries ([] ++ l) = totalEntries l := by
  rfl

theorem rfl_c (l : List Shape) : totalEntries (l ++ []) = totalEntries l := by
  rw [List.append_nil]

theorem rfl_d (s : Shape) : entries (swapShape s) = entries s := by
  rw [entries_swap]
```

## C00-LOGIC
%%%
tag := "sol-C00-LOGIC"
%%%

`logic₁` is a conjunction of two computations. For `logic₂` the witness is `(3, 3)`, which has nine entries and is square, both by computation. In `logic₃`, `obtain` gives the shape `t`, the equation `hs` for `s` and the proof `ht` that `t` is square; after rewriting `s`, the goal is that `swapShape t` is square, which is the backward direction of `isSquare_swap t`.

```lean -keep
theorem logic₁ : entries (2, 3) = 6 ∧ swapShape (2, 3) = (3, 2) := by
  constructor
  · rfl
  · rfl

theorem logic₂ : ∃ s : Shape, entries s = 9 ∧ IsSquare s := by
  exact ⟨(3, 3), rfl, rfl⟩

theorem logic₃ {s : Shape} (h : ∃ t : Shape, s = swapShape t ∧ IsSquare t) :
    IsSquare s := by
  obtain ⟨t, hs, ht⟩ := h
  rw [hs]
  exact (isSquare_swap t).mpr ht
```

## C00-OMEGA
%%%
tag := "sol-C00-OMEGA"
%%%

After `simp only [entries]` the goal of `omega₁` is `n * 2 = n + n`, which is linear because one factor is a fixed number. `omega₂` is linear as it stands. In `omega₃`, `simp` unfolds both definitions and computes the products `1 * n` and `n * 1`, and `omega` finishes the arithmetic.

```lean -keep
theorem omega₁ (n : Nat) : entries (n, 2) = n + n := by
  simp only [entries]
  omega

theorem omega₂ (s : Shape) (h : s.1 + 2 ≤ s.2) : s.1 < s.2 := by
  omega

theorem omega₃ (n : Nat) : totalEntries [(1, n), (n, 1)] = 2 * n := by
  simp [totalEntries, entries]
  omega
```

## C00-APPLY
%%%
tag := "sol-C00-APPLY"
%%%

`IsSquare (swapShape s)` unfolds to `s.2 = s.1`, so after `intro`, `apply Eq.symm` leaves the goal `s.1 = s.2`, which is the assumption. For `apply₂`, the total of `[s, swapShape s]` computes to `entries s + (entries (swapShape s) + 0)`, a sum whose first term is positive. `apply Nat.add_pos_left` reduces the goal to `0 < entries s`, and `entries_pos` proves it.

```lean -keep
theorem apply₁ : ∀ s : Shape, IsSquare s → IsSquare (swapShape s) := by
  intro s h
  apply Eq.symm
  exact h

theorem apply₂ {s : Shape} (h₁ : 0 < s.1) (h₂ : 0 < s.2) :
    0 < totalEntries [s, swapShape s] := by
  apply Nat.add_pos_left
  exact entries_pos h₁ h₂
```

## C00-SIMP
%%%
tag := "sol-C00-SIMP"
%%%

Both proofs unfold `totalEntries`, map `entries` over the list constructor by constructor and add up the sum. The sum of a one-element list ends in `+ 0`, which `Nat.add_zero` removes. In `simp₂`, the equation `entries_swap` turns `entries (swapShape s)` into `entries s`.

```lean -keep
theorem simp₁ (l : List Shape) :
    totalEntries (l ++ [(2, 3)]) = totalEntries l + entries (2, 3) := by
  simp only [totalEntries, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]

theorem simp₂ (s : Shape) :
    totalEntries [s, swapShape s] = entries s + entries s := by
  simp only [totalEntries, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    entries_swap, Nat.add_zero]
```

```lean -show
end Chapter00
```
