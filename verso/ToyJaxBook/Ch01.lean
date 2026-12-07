import VersoManual
import ToyJaxBook.Disclosure

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Values, Types and Proofs" =>
%%%
tag := "ch01"
file := "chapter-01"
%%%

Over six chapters you build Toy JAX, a small language of tensor expressions, together with an optimizer, a stack machine and a compiler. Then you prove in Lean 4 that the compiled program returns the same matrix or the same error as the source expression. A test checks the inputs you try. A proof covers every input. To write one you need a few basic tools: values, their types, and equalities that Lean can check.

This chapter builds those tools, first with numerals and then with the matrices that every later chapter computes with. A matrix has two rows and three entries in each row. What will its shape be after transposition, and where will its upper entries move? Draw the new shape, then state the calculation as an equality and check it in Lean. Finally you prove facts about every matrix, such as `transpose_twice`, which Chapters 3 and 4 reuse.

*Goals.* By the end of this chapter you can do the following.

* Run a Lean file and read the value that `#eval` prints and the type that `#check` prints, including the type `Prop` of an equality.
* Predict the shape and entries of a transposed matrix, state the prediction as an equality and prove it with `rfl` (C01-CALC, C01-WORKSHOP).
* Choose two inputs that tell `transpose` apart from `fakeTranspose`, one by shape and one by entries (C01-PROBE).
* Read the context and goal of an unfinished proof, and prove an equality about every matrix by rewriting with `transpose_twice` (C01-GOAL, C01-TRANSFER).

```lean -show
namespace Chapter01
```

# Install Lean and run the first file
%%%
tag := "ch01-s1"
%%%

In VS Code, complete the Lean 4 extension's Setup Guide. For terminal use, install the toolchain manager `elan` using the manual guide. Exercise checks require Python 3. [Official installation guide](https://lean-lang.org/install/) · [Manual setup](https://lean-lang.org/install/manual/)

Get the learner files in one of two ways. Download practice.zip from the [practice files](practice/index.html) page and extract it into an empty folder, or use a checkout of the book's repository. Both put the Lean project in `pilot/`. Run the commands below from the extracted folder or from the repository folder. Skip the first line if you are already in `pilot/`.

```
cd pilot
elan toolchain install leanprover/lean4:v4.36.0
lean --version
python3 --version
lean Chapter01/First.lean
```

Lean should report version 4.36.0. If this run fails, check the installation and current directory first. Unsolved goals in the later exercises are part of the practice.

```lean (name := firstTerms)
#eval (2 + 3 : Nat)
#check (2 + 3 : Nat)
#check ((2 + 3 : Nat) = 5)
```

```leanOutput firstTerms
5
```

```leanOutput firstTerms
2 + 3 : Nat
```

```leanOutput firstTerms
2 + 3 = 5 : Prop
```

After the colon write the proposition to prove. After `:=` give a proof term. The term `rfl` proves an equality whose two sides reduce to the same expression.

```lean (name := inspectProof)
theorem fiveProof : (2 + 3 : Nat) = 5 := rfl

#check fiveProof
```

```leanOutput inspectProof
Chapter01.fiveProof : 2 + 3 = 5
```

Read the first two outputs as 5 and Nat. On the third line the equality itself has type Prop. On the last line the term has that equality as its type. In a copy of First.lean, change 5 to 6 in the definition of fiveProof and rerun it to see why rfl cannot establish that equality.

Predict the pair of values, then try the command in a scratch file.

```lean (name := addValues)
#eval (3 + 0, 0 + 3)
```

```leanOutput addValues
(3, 3)
```

Lean prints `(3, 3)`. This checks the input 3. Now replace 3 by an unknown natural number `n`. Which equality will `rfl` close, `n + 0 = n` or `0 + n = n`?

```lean
example (n : Nat) : n + 0 = n := by rfl
```

Natural-number addition computes by inspecting its second argument. With 0 there, `n + 0` reduces to `n`. Lean calls the two sides definitionally equal.

```lean +error (name := addLeftAttempt)
example (n : Nat) : 0 + n = n := by rfl
```

```leanOutput addLeftAttempt
Tactic `rfl` failed: The left-hand side
  0 + n
is not definitionally equal to the right-hand side
  n

n : Nat
⊢ 0 + n = n
```

Try the last line on its own. The book checks this diagnostic when it builds. The line above `⊢` gives you an arbitrary natural number. To the right is the equality still to prove. In `0 + n`, computation stops because the second argument is unknown.

```lean
example (n : Nat) : 0 + n = n := by
  exact Nat.zero_add n
```

The theorem `Nat.zero_add` proves the equality for every natural number. Giving it this goal’s `n` produces a proof of exactly the required type, so `exact` closes the goal.

Now build and run the matrix examples.

```
lake build Chapter01
lake env lean Chapter01/Start.lean
```

# Rows, columns, and entries
%%%
tag := "ch01-s2"
%%%

```lean
structure Matrix where
  rows : Nat
  cols : Nat
  entry : Fin rows → Fin cols → Int
```

A `Matrix` is a record with a row count, a column count, and a function that reads an integer at two coordinates. `Fin n` is the type of indices from zero up to, but excluding, n. The first index selects a row and the second selects a column. The types enforce the bounds. For example, a two-row matrix has no row with index 2. Shape is stored separately, so a matrix with zero rows and three columns is distinct from one with zero rows and zero columns.

```lean
def transpose (m : Matrix) : Matrix :=
  ⟨m.cols, m.rows, fun i j => m.entry j i⟩

def shape (m : Matrix) : Nat × Nat := (m.rows, m.cols)
```

```lean
def sample : Matrix :=
  ⟨2, 3, fun i j => Int.ofNat (3 * i.val + j.val) - 2⟩
```

The record notation `⟨…⟩` supplies fields in declaration order. Transposition swaps the axis lengths and reads output entry (i, j) from input entry (j, i). In the examples, `i.val` is the natural-number index without its bound proof. `Int.ofNat` converts the index calculation to an integer before subtraction, which allows negative entries.

# State a calculation as an equality
%%%
tag := "ch01-s3"
%%%

```lean
def toRows (m : Matrix) : List (List Int) :=
  (List.finRange m.rows).map fun i => (List.finRange m.cols).map (m.entry i)

def view (m : Matrix) : (Nat × Nat) × List (List Int) := (shape m, toRows m)
```

`toRows` lists the valid row and column indices in order to display the entries. `view` prints the shape together with the entries. Entry (0, 2) of the 2×3 example is 0. After transposition it is at (2, 0). Check both values and the type shown by the third line.

```lean (name := firstRun)
#eval view sample
#eval view (transpose sample)
#check (shape (transpose sample) = (3, 2))
```

```leanOutput firstRun
((2, 3), [[-2, -1, 0], [1, 2, 3]])
```

```leanOutput firstRun
((3, 2), [[-2, 1], [-1, 2], [0, 3]])
```

```leanOutput firstRun
shape (transpose sample) = (3, 2) : Prop
```

`#eval` computes a value and `#check` shows a type. An equality has type `Prop`. After `theorem`, state the proposition and use `:= by` to start the proof. `rfl` closes an equality whose sides agree by computation.

```lean
theorem computed : shape (transpose sample) = (3, 2) := by
  rfl
```

Apply the real transpose and a fake one to the same input. The fake returns its input unchanged. The last line of the run compares the two shapes in that order. What could a shape comparison miss with a square matrix?

```lean (name := runCandidates)
def fakeTranspose (m : Matrix) : Matrix := m

#eval [shape (transpose sample), shape (fakeTranspose sample)]
```

```leanOutput runCandidates
[(3, 2), (2, 3)]
```

## C01-CALC · Transpose a column
%%%
tag := "C01-CALC"
%%%

```lean
def column : Matrix :=
  ⟨3, 1, fun i _ => 2 - Int.ofNat i.val⟩
```

Fill in `column` on paper and predict the shape and rows of its transpose. Write the prediction in `closedResult` and prove `closedPrediction`. The first check reports an unsolved goal at `done`.

```
cp -n exercises/01/C01-CALC.lean MyC01Calc.lean
python3 check_chapter01.py C01-CALC MyC01Calc.lean
```

In PowerShell, replace each copy command with `Copy-Item source destination` and use a fresh destination filename. Rerun the checker after editing. [Solution](chapter-01/index.html#sol-C01-CALC)

:::disclosure
Hint 1 · Start with the axes

Where do the rows and columns of a 3×1 matrix go?
:::

:::disclosure
Hint 2 · Read the coordinates

Which input coordinate gives the new (0, j)?
:::

# Prove relationships for every matrix
%%%
tag := "ch01-s4"
%%%

The index relationship follows by definition for an arbitrary matrix. Two transpositions restore the axis lengths and send (i, j) to (j, i) and back to (i, j). `cases m` exposes the fields of the matrix. Then `rfl` checks the equality.

```lean
theorem transpose_entry (m : Matrix) (i : Fin m.cols) (j : Fin m.rows) :
    (transpose m).entry i j = m.entry j i := by
  rfl
```

```lean
theorem transpose_twice (m : Matrix) : transpose (transpose m) = m := by
  cases m
  rfl
```

## C01-GOAL · Read the goal for three transpositions
%%%
tag := "C01-GOAL"
%%%

On the first check, read the context above `⊢` and the goal beside it. Prove that three transpositions equal one for any matrix.

```
cp -n exercises/01/C01-GOAL.lean MyC01Goal.lean
python3 check_chapter01.py C01-GOAL MyC01Goal.lean
```

[Solution](chapter-01/index.html#sol-C01-GOAL)

:::disclosure
Hint 1 · Find the inner pair

Which two transpositions apply consecutively to the same matrix?
:::

:::disclosure
Hint 2 · Use an earlier equality

Which subterm matches the left side of transpose\_twice m?
:::

## C01-PROBE · Design inputs that expose the fake transpose
%%%
tag := "C01-PROBE"
%%%

Choose two new inputs that distinguish the candidates. The first is a nonempty rectangle and must give different shapes. The second is square and must give different entries with the same shape. On paper, mark one pair of exchanged coordinates and predict the correct result's shape and entries for each input.

```
cp -n exercises/01/C01-PROBE.lean MyC01Probe.lean
python3 check_chapter01.py C01-PROBE MyC01Probe.lean
```

Edit the two matrices and their predicted results in your copy, then run the checker again. It accepts any inputs that distinguish the two implementations and checks both predictions. [Solution](chapter-01/index.html#sol-C01-PROBE)

:::disclosure
Hint 1 · Start with the axis lengths

When does swapping two lengths change the shape?
:::

:::disclosure
Hint 2 · Pick an off-diagonal pair

What would you observe if both exchanged coordinates held the same value?
:::

## C01-TRANSFER · Transpose four times
%%%
tag := "C01-TRANSFER"
%%%

Write down what goal will remain after the first rewrite. Prove that four transpositions give back any input matrix.

```
cp -n exercises/01/C01-TRANSFER.lean MyC01Transfer.lean
python3 check_chapter01.py C01-TRANSFER MyC01Transfer.lean
```

[Solution](chapter-01/index.html#sol-C01-TRANSFER)

:::disclosure
Hint 1 · Start inside

Find a position where the lemma can be applied to m.
:::

:::disclosure
Hint 2 · Read the remaining goal

How many transpositions remain after one rewrite?
:::

## C01-WORKSHOP · A clock crosses midnight
%%%
tag := "C01-WORKSHOP"
%%%

A clock counts modulo 24. Prove that advancing 23 by two hours shows 1. Replace the proof in your copy with a term that Lean accepts. What type does that term inhabit?

The target after `done` is `advance 23 2 = 1`. Compute the left side by hand before editing the proof.

```
cp -n exercises/01/C01-WORKSHOP.lean My01Workshop.lean
python3 check_exercise.py C01-WORKSHOP My01Workshop.lean
```

On the first check, read `unsolved goals` and the target to the right of `⊢`. [Solution](chapter-01/index.html#sol-C01-WORKSHOP)

:::disclosure
Hint 1 · Read the statement

Read the equality to the right of the colon.
:::

:::disclosure
Hint 2 · Compute both sides

Compute the remainder on the left. Can Lean reduce both sides to the same numeral?
:::

# Looking ahead
%%%
tag := "ch01-s5"
%%%

In this chapter every computation is a Lean term applied to a known matrix, and `transpose` cannot fail. Chapter 2 makes the computation itself a value: an expression tree of literals, named inputs, transposes and additions. An environment supplies the input matrices later, so you can store an expression before knowing its inputs. An evaluator computes the result, or reports a shape mismatch when an addition receives two different shapes.

# Solutions
%%%
tag := "ch01-solutions"
number := false
%%%

## C01-CALC
%%%
tag := "sol-C01-CALC"
%%%

The three rows of the 3×1 input are \[2\], \[1\], and \[0\]. The 1×3 result has the single row \[2, 1, 0\].

```lean -keep
def closedResult : (Nat × Nat) × List (List Int) := ((1, 3), [[2, 1, 0]])

theorem closedPrediction : view (transpose column) = closedResult := by
  rfl
```

## C01-GOAL
%%%
tag := "sol-C01-GOAL"
%%%

Rewrite the inner two transpositions with `transpose_twice m`. The tactic `rw` replaces a term that matches the left side of an equality with the right side.

```lean -keep
theorem transpose_three (m : Matrix) :
    transpose (transpose (transpose m)) = transpose m := by
  rw [transpose_twice m]
```

## C01-PROBE
%%%
tag := "sol-C01-PROBE"
%%%

The 1×2 row \[−1, 0\] becomes 2×1. The 2×2 example puts different numbers at (0, 1) and (1, 0), so their places change while the shape stays the same.

```lean -keep
def rectangle : Matrix := ⟨1, 2, fun _ j => Int.ofNat j.val - 1⟩
def square : Matrix := ⟨2, 2, fun i j => Int.ofNat (2 * i.val + j.val)⟩

def rectanglePrediction : (Nat × Nat) × List (List Int) := ((2, 1), [[-1], [0]])
def squarePrediction : (Nat × Nat) × List (List Int) := ((2, 2), [[0, 2], [1, 3]])
```

## C01-TRANSFER
%%%
tag := "sol-C01-TRANSFER"
%%%

After removing the inner pair, two transpositions remain. Use the same lemma to remove that pair.

```lean -keep
theorem four_transposes (m : Matrix) :
    transpose (transpose (transpose (transpose m))) = m := by
  rw [transpose_twice m, transpose_twice m]
```

## C01-WORKSHOP
%%%
tag := "sol-C01-WORKSHOP"
%%%

Both sides reduce to the numeral 1, so `rfl` is a term of type `advance 23 2 = 1`.

```lean -keep
def advance (hour steps : Nat) := (hour + steps) % 24

theorem clockWrap : advance 23 2 = 1 := by
  rfl
```

```lean -show
end Chapter01
```
