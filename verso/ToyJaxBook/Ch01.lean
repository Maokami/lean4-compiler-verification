import VersoManual
import ToyJaxBook.Disclosure

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Matrix Expressions and Their Values" =>
%%%
tag := "ch01"
file := "chapter-01"
%%%

:::chapterGuide
*In this chapter.* Define matrices, shapes, transposition, and the simplest interpreter for literal, variable, and transpose expressions, then prove that two transposes cancel for every input.

*Prerequisites.* Basic familiarity with integer indices and functions; no prior Lean 4 experience is assumed.

*Next.* Chapter 2 adds matrix addition, shape-mismatch errors, and inductive evaluation rules.
:::

*Lean 4* · [ToyJaxBook.Core.Ch01](lean/Ch01.html) (values and transpose) · [All Lean sources](lean/index.html)

Suppose a compiler receives the expression $`T(T(x))`. Here $`T` means “transpose” and $`x` is the name of an input whose value is not yet known. If the input is the matrix $`A` with the two rows $`[−2, −1, 0]` and $`[1, 2, 3]`, transposition produces the three rows $`[−2, 1]`, $`[−1, 2]` and $`[0, 3]`, and transposing once more gives back $`A`. May the compiler, then, delete both copies of $`T` before it sees the input? What if it deletes only one? A check that succeeds on one input proves nothing about other inputs, and testing a few inputs can let a wrong transformation pass by accident. To answer the question we must first set up two separate things: the expression, and the value that the expression produces.

This book proves that an expression computing with matrices keeps its value when it is rewritten and when it is translated into stack instructions. Chapter 1 builds the smallest piece of that story. There are only three kinds of expression: literals, names and transposition. A single function reads these expressions and produces their values. It is the simplest possible interpreter: it takes an expression and an input and returns a value. Chapter 2 adds addition, so that this function may fail to produce a value, and Chapter 5 builds an optimizer that rewrites expressions on top of this interpreter. By the end of this chapter you should be able to do two things: tell an expression apart from its value, and explain, by following a single coordinate, why two transpositions can be deleted for every input.

*Running Lean before you start.* The definitions, examples and expected outputs of the main text are also in `pilot/Chapter01/Core.lean`, and running that file once now saves trouble later. The exercises have their own starter files, described in the section Exercises. Install Lean by following the [official installation guide](https://lean-lang.org/install/). In VS Code use the Lean 4 extension; if you work in a terminal only, use the version manager `elan`. The checker of the exercises also needs Python 3. Download practice.zip from the [practice files](practice/index.html) page and extract it into an empty folder, or use a checkout of the book's repository. Either way, the Lean project is in `pilot/`. The commands below enter that folder, build the chapter modules once and run this chapter's file.

```
cd pilot
lake build
lake env lean Chapter01/Core.lean
```

The output repeats, in order, the expected outputs that this chapter shows from §1.6 on. Its first line is `((2, 3), [[0, 0, 0], [1, 2, 3]])`.

```lean -show
namespace Chapter01
```

# Matrices and shapes
%%%
tag := "ch01-s1"
%%%

A matrix $`m` consists of a number of rows $`r`, a number of columns $`c`, and an integer $`m[i,j]` at every coordinate with $`0≤i<r` and $`0≤j<c`. Indices count from 0, so $`m[1,0]` is the first entry of the second row. The pair of $`r` and $`c` is called the shape and is written $`r×c`. Two matrices are equal when they have the same shape and the same entry at every coordinate. Matrices whose entries look alike are still different if their shapes differ. The entries in this book are integers; decimals and fractions never appear.

Two matrices accompany us through the whole book. $`A` has two rows and three columns, and $`D` has three rows and one column. The entries of both follow a rule.

:::table +header
*
  * Name
  * Shape
  * Rows
  * Entry rule
*
  * $`A`
  * 2×3
  * \[−2, −1, 0\], \[1, 2, 3\]
  * $`A[i,j]=3i+j−2`
*
  * $`D`
  * 3×1
  * \[2\], \[1\], \[0\]
  * $`D[i,0]=2−i`
:::

Let us rebuild the rows of the table from the rules. $`A[0,0]=3·0+0−2=−2` and $`A[1,2]=3·1+2−2=3`. The three entries of the first row, at $`j=0,1,2`, are $`−2,−1,0`, and the second row is $`1,2,3`. $`D` has only one column, so $`D[0,0]=2`, $`D[1,0]=1` and $`D[2,0]=0`. The shape is information separate from the entries. We need this distinction again at the end of §1.5, where the boundary cases include matrices with no entries at all.

# Transposition by hand
%%%
tag := "ch01-s2"
%%%

The transpose of a matrix swaps its rows and columns. If $`m` is $`r×c`, its transpose $`τ(m)` is $`c×r` and has the entry $`m[j,i]` at coordinate $`(i,j)`. Let us read $`τ(A)` coordinate by coordinate. Since $`A` is $`2×3`, $`τ(A)` is $`3×2` and its coordinates satisfy $`0≤i<3` and $`0≤j<2`. Each coordinate reads the swapped position in $`A`.

:::table +header
*
  * Coordinate of $`τ(A)`
  * Position read
  * Value
*
  * (0,0)
  * $`A[0,0]`
  * −2
*
  * (0,1)
  * $`A[1,0]`
  * 1
*
  * (1,0)
  * $`A[0,1]`
  * −1
*
  * (1,1)
  * $`A[1,1]`
  * 2
*
  * (2,0)
  * $`A[0,2]`
  * 0
*
  * (2,1)
  * $`A[1,2]`
  * 3
:::

So the rows of $`τ(A)` are \[−2, 1\], \[−1, 2\], \[0, 3\]. Transposing once more restores the shape $`2×3`, and coordinate $`(i,j)` reads $`(j,i)` of $`τ(A)`. $`τ(τ(A))[0,1]` is $`τ(A)[1,0]=−1`, and $`τ(τ(A))[1,0]` is $`τ(A)[0,1]=1`. Reading all six coordinates gives the rows \[−2, −1, 0\], \[1, 2, 3\], which is $`A`. Following a single entry shows the same thing. The 1 in the second row and first column of $`A` moves to the first row and second column of $`τ(A)`, and the second transposition puts it back. In coordinates this is $`(1,0)→(0,1)→(1,0)`. Let us try $`D` as well. $`τ(D)` is $`1×3` and $`τ(D)[0,j]=D[j,0]`, so its row is \[2, 1, 0\]. Transposing once more returns the $`3×1` column, which is $`D`.

Now let us test a transformation that deletes only one transposition. Suppose a ‘fake optimization’ replaces $`T(T(x))` with $`T(x)`. If the transformation were correct, the two expressions would produce the same value for every input. $`T(T(x))` says to transpose the input twice (expressions and values are defined in §1.3 and §1.4), and its value is the input $`m` itself. The value of $`T(x)` is $`τ(m)`, so the test compares $`m` with $`τ(m)` for each input. We chose three inputs. Besides $`A` there are two $`2×2` matrices. $`P[i,j]=i+j`, so the rows of $`P` are \[0, 1\], \[1, 2\]; and $`Q[i,j]=2i+j`, so the rows of $`Q` are \[0, 1\], \[2, 3\].

:::table +header
*
  * Input $`m`
  * Value of $`T(T(x))`
  * Value of $`T(x)`
  * The two values
*
  * $`P`
  * 2×2, \[0, 1\], \[1, 2\]
  * 2×2, \[0, 1\], \[1, 2\]
  * Equal. The fake transformation goes unnoticed.
*
  * $`A`
  * 2×3, \[−2, −1, 0\], \[1, 2, 3\]
  * 3×2, \[−2, 1\], \[−1, 2\], \[0, 3\]
  * The shapes differ.
*
  * $`Q`
  * 2×2, \[0, 1\], \[2, 3\]
  * 2×2, \[0, 2\], \[1, 3\]
  * Same shape; the entries at coordinate $`(0,1)` differ, 1 versus 2.
:::

Had we tested with $`P` alone, we would have believed the fake transformation, because $`P[i,j]=P[j,i]` and transposition leaves the matrix unchanged. $`A` exposes the transformation as false by its shape, and $`Q` by an entry within the same shape. A matrix that is not square gives the fake away by its shape alone; a square matrix that is not symmetric must be examined entry by entry. One counterexample shows that a transformation is wrong, but the fact that a few inputs pass is no evidence that it is right. We need a proof for every input. To prove something without knowing the input, we need an expression that names the place where the input goes.

# Expressions and environments
%%%
tag := "ch01-s3"
%%%

A compiler receives not the result of a computation but a text that describes the computation. To tell whether two transpositions are adjacent it must be able to read the form of an expression, so we write expressions as _data_, not as values. This chapter has three kinds of expression. A literal $`⟨m⟩` holds the matrix $`m` itself, a variable $`x` is a name, and a transposition $`T(e)` means “transpose the expression $`e`”. Drawn as a tree, $`T(T(x))` looks like this.

```
T
└─ T
   └─ x
```

Writing an expression as a tree rather than as a value is how Chapter 1 of the companion book _Programming Languages_ (PL) treats the arithmetic expression $`x+4`. An expression is a finite tree, and its value is the result of reading the tree. We need the tree in hand to rewrite it in Chapter 4. With only the value, we could compute whether $`T(T(x))` and $`x` produce the same value, but we could not see that the expression contains two transpositions. The difference between expressions and values shows up here as well. The literal $`⟨A⟩` and the variable $`x` produce the same value $`A` in an environment that gives $`A` to $`x`, yet they are different trees; in an environment that gives $`D` to $`x`, even their values differ.

The expression does not say which matrix the name $`x` stands for. An environment is what gives matrices to names.

*Definition 1.1 (Expressions and environments).* An expression is a finite tree built by $`e ::= ⟨m⟩ \mid x \mid T(e)`, where $`m` is a matrix and $`x` is a name. An environment $`ρ` is a function that gives one matrix to every name. A name has no shape of its own; it gets one the moment an environment fixes its matrix.

We write $`L_1` for the set of all expressions of this chapter. Chapter 2 uses a larger language that adds addition, and the expressions of this chapter sit inside it as the same trees. The book uses two environments. $`ρ_A` gives $`A` to the name $`x` and $`D` to every other name. $`ρ_D` gives $`D` to every name. The running example of this chapter uses only $`x`, but Chapter 4 uses another name $`y`, so we fix the environments this way from the start. The next table sets a few expressions side by side, each with a reading of its tree.

:::table +header
*
  * Expression
  * Reading
  * Shape of the value under $`ρ_A`
*
  * $`x`
  * A single name. A leaf.
  * 2×3
*
  * $`⟨D⟩`
  * A literal holding the matrix $`D`. A leaf.
  * 3×1
*
  * $`T(x)`
  * Transpose $`x`.
  * 3×2
*
  * $`T(T(x))`
  * Transpose the transpose of $`x`.
  * 2×3
*
  * $`T(⟨D⟩)`
  * Transpose the literal $`D`.
  * 1×3
:::

# The value of an expression
%%%
tag := "ch01-s4"
%%%

The value of an expression is computed from the leaves of its tree up to the root. The value of a literal is its matrix, the value of a variable is the matrix that the environment gives it, and the value of a transposition is the transpose of its child's value. These three lines are the whole definition.

*Definition 1.2 (Transposition and the value of an expression).* For a matrix $`m`, if $`m` is $`r×c`, its transpose $`τ(m)` is the matrix of shape $`c×r` with $`τ(m)[i,j]=m[j,i]`. The value $`v_ρ(e)` of an expression $`e` under an environment $`ρ` is defined by the following three equations.

$$`v_ρ(⟨m⟩)=m,\qquad v_ρ(x)=ρ(x),\qquad v_ρ(T(e))=τ(v_ρ(e))`

Read the third equation as follows: “the value of $`T(e)` is obtained by first computing the value of $`e` and then transposing that matrix.” Let us follow the value of $`T(T(x))` under $`ρ_A` through the equations. The outer $`T` needs the value of the inner $`T(x)`, and the inner $`T` needs the value of $`x`, so the computation starts at $`x` and climbs one layer at a time.

$$`v_ρ(T(T(x)))=τ(v_ρ(T(x)))=τ(τ(v_ρ(x)))=τ(τ(ρ_A(x)))=τ(τ(A))=A`

Collecting the same computation for each subexpression in both environments gives the table below.

:::table +header
*
  * Subexpression
  * Value under $`ρ_A`
  * Value under $`ρ_D`
*
  * $`x`
  * $`A`, 2×3
  * $`D`, 3×1
*
  * $`T(x)`
  * $`τ(A)`, 3×2, \[−2, 1\], \[−1, 2\], \[0, 3\]
  * $`τ(D)`, 1×3, \[2, 1, 0\]
*
  * $`T(T(x))`
  * $`τ(τ(A))=A`
  * $`τ(τ(D))=D`
:::

The same definition reads other expressions too. Under $`ρ_A` the value of the name $`y` is $`ρ_A(y)=D`, and the value of the literal $`⟨D⟩` is $`D` whatever the environment. The value of the expression $`T(⟨D⟩)` is $`τ(D)` in every environment.

This definition makes one deliberate simplification: every expression has a value. The three kinds of expression produce a matrix in any environment. Expressions that end in a shape error instead of a matrix value come from addition, which we meet in §1.7. For such an expression there is no matrix $`v_ρ(e)`, so the definition breaks down; Chapter 2 removes this simplification.

One more point of the definition deserves attention. $`v_ρ(T(e))` is determined by the value $`v_ρ(e)` of $`e` alone and does not use what kind of tree $`e` is. Whether $`e` is a variable or an expression with ten layers of transposition, its value is a single matrix. The proof in the next section uses this point.

# Proof of double transposition
%%%
tag := "ch01-s5"
%%%

Theorem 1.3 asks, for every environment, whether $`T(T(x))` may be replaced with $`x`. Statement (b), about expressions, follows from statement (a), about matrices. Chapter 4 cites (a) under the name ‘matrix law’.

*Theorem 1.3 (Double transposition).* (a) For every matrix $`m`, $`τ(τ(m))=m`. (b) For every environment $`ρ` and every expression $`e∈L_1`, $`v_ρ(T(T(e)))=v_ρ(e)`.

The proof of (a) has two steps. Two matrices are equal when their shapes are equal and their entries agree at every coordinate, so we prove the shape and the entries separately.

_Proof of (a), step 1: the axes come back._ Let $`m` be $`r×c`. Then $`τ(m)` is $`c×r`, and $`τ(τ(m))` swaps the numbers of rows and columns of $`τ(m)`, so it is $`r×c`. Swapping twice puts the numbers of rows and columns back in place. Hence $`τ(τ(m))` and $`m` have the same shape.

_Proof of (a), step 2: the coordinates come back._ Take any coordinate $`(i,j)` with $`0≤i<r` and $`0≤j<c`. Since $`τ(m)` is $`c×r`, the coordinate $`(j,i)` is valid ($`j<c`, $`i<r`). Apply the definition of $`τ` twice: $`τ(τ(m))[i,j]=τ(m)[j,i]=m[i,j]`. The first equality applies the definition to $`τ(m)`, the second to $`m`. The coordinate travels $`(i,j)→(j,i)→(i,j)` and returns. The shapes are equal and the entries agree at every coordinate, so $`τ(τ(m))=m`. □

The six coordinates we read in $`A` in §1.2 are one instance of this proof. The proof used none of the entries of $`A`. It used only the fact that the shape is $`r×c` and the definition of $`τ`. That is why the same proof reads for $`A`, for $`D`, and for a matrix with a million entries.

_Proof of (b)._ Take any environment $`ρ` and any expression $`e`, and let $`m=v_ρ(e)`. However large the tree $`e` is, $`m` is a single matrix. Using the third equation of Definition 1.2 twice gives $`v_ρ(T(T(e)))=τ(v_ρ(T(e)))=τ(τ(v_ρ(e)))=τ(τ(m))`. Part (a) gives $`τ(τ(m))=m`, and $`m=v_ρ(e)`, so $`v_ρ(T(T(e)))=v_ρ(e)`. □

The proof of (b) uses neither a case analysis on the form of $`e` nor induction on $`e`. As we saw at the end of the previous section, the value of $`T(e)` depends only on the value of $`e`, so the proof uses only facts about that value $`m`, not about $`e`. We can now answer the question from the beginning of the chapter. Without knowing the input, we may replace $`T(T(x))` with $`x`. Wherever an expression has the form $`T(T(e))` it may be replaced with $`e`, and a theorem proved once can be applied again and again. $`T(T(T(T(x))))` has the same value as $`T(T(x))` by the theorem with $`e=T(T(x))`, and the same value as $`x` by the theorem applied again with $`e=x`. With three layers of transposition the theorem applies only once. $`T(T(T(e)))` is the theorem applied to $`T(e)`, so its value is $`v_ρ(T(e))`, that is, $`τ(v_ρ(e))`. Exercises [C01-GOAL](chapter-01/index.html#C01-GOAL) and [C01-VALUE](chapter-01/index.html#C01-VALUE) prove this fact for matrices and for expressions respectively.

The same theorem also judges the fake transformation. If replacing $`T(T(x))` with $`T(x)` were correct in every environment, then by part (b) of the theorem the value $`τ(m)` of $`T(x)` would have to equal $`m`. But $`τ(m)=m` requires the shapes $`r×c` and $`c×r` to be equal, so the matrix must be square, and even for a square matrix $`Q[0,1]=1` differs from $`τ(Q)[0,1]=Q[1,0]=2`. The three inputs in the table of §1.2 are three scenes of this argument.

Let us test with four statements how the definitions behave at the extremes. Predict whether each is true or false before reading on.

1. For every matrix $`m`, $`τ(m)` and $`m` have the same shape.
1. For every square matrix $`m`, $`τ(m)=m`.
1. The two matrices with no entries, $`Z_{0×3}` and $`Z_{3×0}`, are equal.
1. $`τ(τ(m))=m` holds even for matrices with no entries.

The first is false. $`A` is $`2×3` and $`τ(A)` is $`3×2`. The shapes agree only for square matrices. The second is false too. $`Q` is square, but the rows of $`τ(Q)` are \[0, 2\], \[1, 3\], so it differs from $`Q`. A matrix with $`τ(m)=m` is called symmetric, and $`P` is an example. The third is false as well. Neither matrix has a coordinate, so there is no entry to read, but their shapes $`0×3` and $`3×0` differ. Written as lists of rows, the difference becomes visible. $`Z_{0×3}` has no rows, so it is the empty list, while $`Z_{3×0}` has three rows, each of them empty. On the other hand, $`Z_{0×3}` and $`Z_{0×0}` both have the empty list of rows, so the lists alone cannot tell them apart, yet their shapes $`0×3` and $`0×0` make them different matrices. Here the remark of §1.1, that the shape is information separate from the entries, does its work. The fourth is true. When there is no valid coordinate, step 2 has nothing to check, and step 1 restores the shape. Concretely, $`τ(Z_{0×3})=Z_{3×0}` and $`τ(Z_{3×0})=Z_{0×3}`.

# Matrices and a first proof in Lean
%%%
tag := "ch01-s6"
%%%

Let us move the definitions and proofs so far into Lean, starting with matrices. A matrix is a structure `Matrix` with three parts: the number of rows `rows`, the number of columns `cols`, and a function `entry` that takes a coordinate and returns an integer.

```lean
structure Matrix where
  rows : Nat
  cols : Nat
  entry : Fin rows → Fin cols → Int
```

The code of this section is in `pilot/Chapter01/Core.lean`. Run `lake env lean Chapter01/Core.lean` in `pilot/` and compare what it prints with the expected outputs below.

`Fin n` is the type of natural numbers that are at least 0 and less than $`n`. The first coordinate of `entry` is a `Fin rows` and the second a `Fin cols`, so the type rejects any coordinate out of range. The type takes over the condition ‘valid coordinate’ that Definition 1.2 had to state every time. We do not represent a matrix as a list of lists of integers, because such a list can be inconsistent, with rows of different lengths. In a structure with the two axes as fields, the shape can be read directly from the fields, and these fields are also the shape that Chapter 2 records in its errors. Entries are Lean's `Int`.

Transposition and shape take one line each. `⟨a, b, c⟩` is the anonymous constructor, which builds a value by listing the fields of the structure in order, and `fun i j => …` is a function of two coordinates. `transpose` swaps the axes and reads the old `(j, i)` at the new `(i, j)`. This is the first sentence of Definition 1.2.

```lean
def transpose (m : Matrix) : Matrix :=
  ⟨m.cols, m.rows, fun i j => m.entry j i⟩
```

```lean
def shape (m : Matrix) : Nat × Nat := (m.rows, m.cols)
```

To see a matrix on the screen we must turn it into a list of rows. Since `entry` is a function, Lean cannot print a `Matrix` as it is, and `#eval sample` reports the error “could not synthesize a `Repr` or `ToString` instance”. `toRows` reads every row index and column index in turn and builds a list of lists of integers, and `view` pairs the shape with the list of rows.

```lean
def toRows (m : Matrix) : List (List Int) :=
  (List.finRange m.rows).map fun i => (List.finRange m.cols).map (m.entry i)
```

```lean
def view (m : Matrix) : (Nat × Nat) × List (List Int) := (shape m, toRows m)
```

$`A` and $`D` are `sample` and `column` of this module. `sample` subtracts 2 from `3 * i.val + j.val`. `i.val` extracts the number of a `Fin` as a natural number, and `Int.ofNat` turns it into an integer before the subtraction.

```lean
def sample : Matrix :=
  ⟨2, 3, fun i j => Int.ofNat (3 * i.val + j.val) - 2⟩
```

```lean
def column : Matrix :=
  ⟨3, 1, fun i _ => 2 - Int.ofNat i.val⟩
```

Changing the order gives wrong values. If, as in `natSample` below, we subtract in the natural numbers first, $`0−2` becomes 0 instead of a negative number, and the first row comes out as \[0, 0, 0\] instead of \[−2, −1, 0\]. A wrong matrix is built without any error message, so whenever you define a new matrix, read a few of its entries with `#eval view …`.

```lean (name := natSub)
def natSample : Matrix := ⟨2, 3, fun i j => Int.ofNat (3 * i.val + j.val - 2)⟩

#eval view natSample
```

```leanOutput natSub
((2, 3), [[0, 0, 0], [1, 2, 3]])
```

We give these two the names $`A` and $`D`. $`B` is used in §1.7.

```lean (name := matrices)
def A : Matrix := sample
def D : Matrix := column
```

Now for Theorem 1.3 (a). `theorem` declares a named proposition together with its proof. The proposition goes after the colon and the proof after `:=`. We start with $`τ(m)[i,j]=m[j,i]`, one step of the return of the coordinates. This equation is the definition itself, so `rfl` closes it. `rfl` says that the two sides are the same term once the definitions are unfolded.

```lean
theorem transpose_entry (m : Matrix) (i : Fin m.cols) (j : Fin m.rows) :
    (transpose m).entry i j = m.entry j i := by
  rfl
```

The whole of (a) is `transpose_twice`. Its proof has two lines. `cases m` takes the structure `m` apart into its three fields `rows`, `cols` and `entry`, turning the assumption of an arbitrary matrix into the concrete form `⟨r, c, f⟩`. The three fields of the result of applying `transpose` twice then compute to `r`, `c` and `f`, and `rfl` closes the goal.

```lean
theorem transpose_twice (m : Matrix) : transpose (transpose m) = m := by
  cases m
  rfl
```

Both steps of the paper proof are in these two lines. The axes of step 1 are the fact that `rows`, swapped twice, computes to `r`; the coordinates of step 2 are the fact that `entry`, swapped twice, computes to `fun i j => f i j`. We can also state the two steps as separate theorems. For the axes, the number of rows and the number of columns are each `rfl`. For the coordinates, we chain with `.trans` the two equations obtained from `transpose_entry`, once for `transpose m` and once for `m`. `.trans` turns `a = b` and `b = c` into `a = c`.

```lean (name := twice_axes)
theorem transpose_twice_rows (m : Matrix) : (transpose (transpose m)).rows = m.rows := rfl

theorem transpose_twice_cols (m : Matrix) : (transpose (transpose m)).cols = m.cols := rfl
```

```lean (name := twice_entry)
theorem transpose_twice_entry (m : Matrix) (i : Fin m.rows) (j : Fin m.cols) :
    (transpose (transpose m)).entry i j = m.entry i j :=
  (transpose_entry (transpose m) i j).trans (transpose_entry m j i)
```

:::table +header
*
  * Prose proof in §1.5
  * Lean proof
*
  * Step 1: $`τ(τ(m))` has $`r` rows.
  * `transpose_twice_rows`, `rfl`
*
  * Step 1: $`τ(τ(m))` has $`c` columns.
  * `transpose_twice_cols`, `rfl`
*
  * Step 2: $`τ(τ(m))[i,j]=τ(m)[j,i]`
  * `transpose_entry (transpose m) i j`
*
  * Step 2: $`τ(m)[j,i]=m[i,j]`
  * `transpose_entry m j i`
*
  * Chain the two equations.
  * `.trans`
*
  * Equal shapes and equal entries make equal matrices.
  * `cases m` and `rfl` in `transpose_twice`
:::

A structure is a bundle of its three fields. If the fields agree one by one, the structures are equal. Lean regards a structure value reassembled from its own fields as equal to the original, so `rfl` alone, without `cases m`, also proves the theorem. This book keeps `cases m` so that one line matches the step ‘take the structure apart into its fields’ of the paper proof. The last row of the table is therefore not a principle that Lean uses here: after `cases m` both sides are literally the same structure. Stating ‘equal shapes and equal entries make equal matrices’ as a lemma would require the equalities of `rows` and `cols` first, because before them the two `entry` functions do not even have the same type.

`#check` shows the type of an expression or a theorem. The second line answers that `Fin 3` is a type. The first and third lines show that theorems have types too. The theorem `transpose_twice` is a value that proves the proposition `transpose (transpose m) = m` for every matrix `m`. Given one matrix as an argument, it yields a proof of the equation for that matrix; the third line is an example. A theorem about ‘every `m`’ is used like a function.

```lean (name := checks)
#check @transpose_twice
#check Fin 3
#check transpose_twice A
```

```leanOutput checks
transpose_twice : ∀ (m : Matrix), transpose (transpose m) = m
```

```leanOutput checks
Fin 3 : Type
```

```leanOutput checks
transpose_twice A : transpose (transpose A) = A
```

Next come expressions. The three forms of Definition 1.1 become the three constructors of the data type `Expr`. `inductive` declares a new data type, and each line below it gives one way to build a value. The constructor `lit` takes a matrix, `var` a name, and `trans` one child expression. A child may itself be an `Expr`, so finite trees of any size can be built. An environment is a function from names to matrices. `abbrev` gives a type a short alias; to Lean, `Env` and `String → Matrix` are the same type.

```lean (name := Expr)
inductive Expr where
  | lit (matrix : Matrix)
  | var (name : String)
  | trans (child : Expr)
```

```lean (name := Env)
abbrev Env := String → Matrix
```

The three equations of Definition 1.2 become the three lines of `value`. Pattern matching chooses a line according to the constructor that built the expression and names the constructor's arguments. The third line calls `value ρ e` itself on the child `e`. Because the argument shrinks to a child, Lean sees that the definition terminates. This style of definition is called structural recursion. The three theorems that state the three lines as equations are `rfl`, since unfolding the definition makes both sides the same term.

```lean (name := value)
def value (ρ : Env) : Expr → Matrix
  | .lit m => m
  | .var x => ρ x
  | .trans e => transpose (value ρ e)
```

```lean (name := value_eqs)
theorem value_lit (ρ : Env) (m : Matrix) : value ρ (.lit m) = m := rfl

theorem value_var (ρ : Env) (x : String) : value ρ (.var x) = ρ x := rfl

theorem value_trans (ρ : Env) (e : Expr) :
    value ρ (.trans e) = transpose (value ρ e) := rfl
```

Expressions are written with a dot before the constructor. `.trans (.var "x")` abbreviates `Expr.trans (Expr.var "x")` and can be used when Lean knows the type. Below are some expressions from the table. The environments `ρA` and `ρD` are built from a function that gives its first argument to `x` and its second argument to every other name. `if … then … else` decides whether the name is `"x"`, and `==` compares two strings.

```lean (name := exprs)
def tx : Expr := .trans (.var "x")
def tD : Expr := .trans (.lit D)
```

```lean (name := inputs)
def inputs (x y : Matrix) : Env :=
  fun name => if name == "x" then x else y

def ρA : Env := inputs A D
def ρD : Env := inputs D D
```

The expression `doubleT` is $`T(T(x))`. Its values in the two environments match the last row of the table in §1.4.

```lean (name := doubleT)
def doubleT : Expr := .trans (.trans (.var "x"))
```

```lean (name := evalDoubleT)
#eval view (value ρA doubleT)
#eval view (value ρD doubleT)
```

```leanOutput evalDoubleT
((2, 3), [[-2, -1, 0], [1, 2, 3]])
```

```leanOutput evalDoubleT
((3, 1), [[2], [1], [0]])
```

The first line is $`τ(τ(A))=A` and the second is $`τ(τ(D))=D`. These are values in two environments only, so the general theorem is still needed. Theorem 1.3 (b) is that general theorem, and its proof turns the three equalities of the paper proof into three steps of a single `rw` line. `rw [h]` finds a part of the goal that matches the left-hand side of the equation `h` and replaces it with the right-hand side. If the two sides of the goal then become syntactically identical (up to reducible definitions), `rw` closes it with `rfl` automatically. Otherwise the rewritten goal remains and needs more proof. When it holds only after further definitions are unfolded, as in some proofs of Chapter 2, an explicit `rfl` closes it. The paper's $`m=v_ρ(e)` is `value ρ e` in Lean.

```lean (name := value_trans_trans)
theorem value_trans_trans (ρ : Env) (e : Expr) :
    value ρ (.trans (.trans e)) = value ρ e := by
  rw [value_trans, value_trans, transpose_twice]
```

:::disclosure
Lean 4 formalization · `Chapter01.value_trans_trans`

The companion module `ToyJaxBook.Core.Ch01` proves `value_trans_trans` for every environment and expression. [View full proof](lean/Ch01.html#value_trans_trans).
:::

Let us follow how each step changes the goal. In the goal, Lean displays `.trans (.trans e)` as `e.trans.trans`. It is the same expression.

:::table +header
*
  * Stage
  * Goal
  * Equality on paper
*
  * Start
  * `value ρ e.trans.trans = value ρ e`
  * $`v_ρ(T(T(e)))=v_ρ(e)`
*
  * `rw [value_trans]` once
  * `transpose (value ρ e.trans) = value ρ e`
  * $`v_ρ(T(T(e)))=τ(v_ρ(T(e)))`
*
  * `rw [value_trans]` twice
  * `transpose (transpose (value ρ e)) = value ρ e`
  * $`τ(v_ρ(T(e)))=τ(τ(v_ρ(e)))`
*
  * `rw [transpose_twice]`
  * `value ρ e = value ρ e`, closed by `rfl`.
  * $`τ(τ(m))=m`, Theorem 1.3 (a)
:::

The first `rw [value_trans]` rewrites the outermost part of the goal that matches the pattern `value ?ρ (.trans ?e)`. There `?e` is `.trans e`, so `value ρ e.trans` remains in the result, and using the same rule once more rewrites that part too. The proof can also be shortened to the proof term `transpose_twice (value ρ e)`. The type of `transpose_twice (value ρ e)` is `transpose (transpose (value ρ e)) = value ρ e`, which is the goal once the definition of `value` is unfolded ([C01-VALUE](chapter-01/index.html#C01-VALUE)). The remark in the paper proof that ‘the value of $`T(e)` depends only on the value of $`e`’ is the fact that the third line of `value` uses only `value ρ e`, and the two `rw` steps above use that line.

Finally, the boundary cases in Lean. To write a matrix with no entries we must state, in place of `entry`, that no coordinate can be received. `Fin 0` has no values at all. `i.elim0` means “given a value of `Fin 0`, anything can be built”. The three matrices below are $`Z_{0×3}`, $`Z_{3×0}` and $`Z_{0×0}` of §1.5, and the last line looks at $`τ(Z_{0×3})`.

```lean (name := emptyMatrices)
def Z03 : Matrix := ⟨0, 3, fun i _ => i.elim0⟩
def Z30 : Matrix := ⟨3, 0, fun _ j => j.elim0⟩
def Z00 : Matrix := ⟨0, 0, fun i _ => i.elim0⟩

#eval view Z03
#eval view Z30
#eval view Z00
#eval view (transpose Z03)
```

```leanOutput emptyMatrices
((0, 3), [])
```

```leanOutput emptyMatrices
((3, 0), [[], [], []])
```

```leanOutput emptyMatrices
((0, 0), [])
```

```leanOutput emptyMatrices
((3, 0), [[], [], []])
```

The row lists of $`Z_{0×3}` and $`Z_{0×0}` are both empty; only the shapes differ. The last line is evidence that $`τ(Z_{0×3})` is $`Z_{3×0}`. Last, let us run the test of the fake transformation in Lean. `twice` computes the value of $`T(T(x))` in the environment `fun _ => m`, which gives the input $`m` to every name, and `once` computes the value of $`T(x)`. Each line of output is one input, and the table of §1.2 comes out exactly.

```lean (name := trialMatrices)
def P : Matrix := ⟨2, 2, fun i j => Int.ofNat (i.val + j.val)⟩
def Q : Matrix := ⟨2, 2, fun i j => Int.ofNat (2 * i.val + j.val)⟩
```

```lean (name := trial)
def twice (m : Matrix) : (Nat × Nat) × List (List Int) :=
  view (value (fun _ => m) doubleT)

def once (m : Matrix) : (Nat × Nat) × List (List Int) :=
  view (value (fun _ => m) (.trans (.var "x")))

#eval [twice P, once P]
#eval [twice A, once A]
#eval [twice Q, once Q]
```

```leanOutput trial
[((2, 2), [[0, 1], [1, 2]]), ((2, 2), [[0, 1], [1, 2]])]
```

```leanOutput trial
[((2, 3), [[-2, -1, 0], [1, 2, 3]]), ((3, 2), [[-2, 1], [-1, 2], [0, 3]])]
```

```leanOutput trial
[((2, 2), [[0, 1], [2, 3]]), ((2, 2), [[0, 2], [1, 3]])]
```

In the first line the two values for $`P` are equal, in the second line the shapes for $`A` differ, and in the third line the shapes for $`Q` agree but the entries differ. These three lines check the counterexamples to the fake transformation by computation, while `value_trans_trans` above proves that deleting both transpositions is right.

The three observations can also be stated as theorems. `.1` and `.2` are the first and second components of a pair, here the shape and the list of rows. Both sides are concrete values, so `decide` confirms by computation that each proposition is true.

```lean
theorem undetected : once P = twice P := by decide
theorem shape_detects : (once A).1 ≠ (twice A).1 := by decide
theorem entry_detects : (once Q).1 = (twice Q).1 ∧ (once Q).2 ≠ (twice Q).2 := by decide
```

# Adding requires matching shapes
%%%
tag := "ch01-s7"
%%%

The theorem of this chapter is about expressions with transposition only. The expression $`E` that the book follows to the end contains an addition. Chapter 2 uses $`E=T(T(x+⟨B⟩))`, which puts $`x+⟨B⟩` in place of the leaf $`x`. Here $`B` is the $`2×3` matrix whose entries are all 1, and the sum of two matrices of the same shape adds them coordinate by coordinate.

```lean (name := matrixB)
def B : Matrix := ⟨2, 3, fun _ _ => 1⟩
```

Under $`ρ_A` the value of $`x` is $`A`, and $`A` and $`B` are both $`2×3`, so adding $`A[i,j]+1` at each coordinate gives the sum $`S`. The rows of $`S` are \[−1, 0, 1\], \[2, 3, 4\]. Under $`ρ_D`, however, the value of $`x` is $`D`, which is $`3×1`, while $`B` is $`2×3`, so the coordinates cannot be paired. The numbers of rows, 3 and 2, and of columns, 1 and 3, both differ. There is no sum, so the expression $`x+⟨B⟩` has no value in this environment.

Let us say exactly how this affects Theorem 1.3. The proof of part (b) assumed that there is a matrix $`m=v_ρ(e)`. With addition, the value of $`e=x+⟨B⟩` does not exist under $`ρ_D`, so this one line fails. Theorem 1.3 says nothing about $`E`. To say whether the two transpositions may still be deleted once addition is present, we must put the outcome ‘no value’ into the definition and decide how that outcome passes through two transpositions. Chapter 2 allows both values and errors as results of evaluation, and Chapter 4 deletes the two transpositions of $`E` on that basis.

We also record the limits of this chapter. Entries are integers, so floating-point rounding and integer overflow are not covered. Since the environments give a matrix to every name, there is no failure of the form ‘undefined name’ either. Matrix multiplication, inverse matrices and tensors of three or more dimensions are outside the scope of this book. Unlike NumPy and JAX, the language of this book does not broadcast: adding a 1×3 matrix to a 2×3 matrix is a shape error here, whereas JAX would repeat the row. A library-grade theory of matrices exists in Mathlib, Lean's mathematics library. Mathlib represents a matrix as a function whose row and column indices are types, and `Matrix.transpose_transpose` states the same law as Theorem 1.3 (a). This book uses a structure with the shape as fields, because the shape must exist as a value to be recorded in the errors of Chapter 2. The rest of this chapter's design, expressions as trees and values read by recursion, carries over to matrices what Chapter 1 of PL does for integer expressions.

Let us also note once where the book is going. The same $`E` returns in every chapter from a new point of view.

:::table +header
*
  * Chapter
  * What it adds
  * What it asks about $`E`
*
  * 1
  * Literals, names, transposition and values
  * May the two transpositions of $`T(T(x))` be deleted for every input?
*
  * 2
  * Addition and the first error
  * If $`x=D`, which error does $`E` produce?
*
  * 3
  * Rewrite rules and optimization
  * Does the expression with the two transpositions deleted produce the same value and the same error?
*
  * 4
  * Stack machine
  * When the folded expression is translated into instructions, where do intermediate values remain?
*
  * 5
  * Code generation
  * Does the generated code keep the promise of the source whatever is appended after it?
:::

# Lean constructs introduced in this chapter
%%%
tag := "ch01-s8"
%%%

For each kind we give only the name and a one-line description.

:::table +header
*
  * Kind
  * Name
  * One-line description
*
  * Declaration
  * `structure`
  * Declares a type of values with fields (`Matrix`). A field is read as in `m.rows`.
*
  * Declaration
  * `inductive` (data type)
  * Declares a type whose values are built by constructors (`Expr`). With children of its own type, its values are finite trees.
*
  * Declaration
  * `def`, pattern matching, structural recursion
  * Defines a function, one line per constructor, calling itself again on children (`value`).
*
  * Declaration
  * `abbrev`
  * Gives a short name to a type or a value (`Env`).
*
  * Declaration
  * `theorem`, `by`
  * Declares a named proposition and its proof. A proof written with tactics goes after `by`.
*
  * Type
  * `Nat`, `Int`, `Fin n`
  * Natural numbers, integers, and natural numbers at least 0 and less than $`n`. The range of a coordinate becomes part of the type.
*
  * Notation
  * `⟨…⟩`, `fun … => …`
  * Builds a structure value from its fields in order, and writes a function without a name.
*
  * Notation
  * `if … then … else`, `==`
  * Chooses a value by a condition, and compares two values.
*
  * Command
  * `#eval`, `#check`
  * Computes and prints an expression, and shows the type of an expression or a proposition.
*
  * Tactic and proof term
  * `rfl`
  * Closes a goal whose two sides become the same term once definitions are unfolded.
*
  * Tactic and proof term
  * `rw [h]`
  * Replaces the left-hand side of the equation `h` in the goal with its right-hand side. If the two sides become syntactically identical (up to reducible definitions), closes the goal with `rfl`; otherwise the rewritten goal remains.
*
  * Tactic and proof term
  * `cases`
  * Takes a structure apart into its fields. This chapter uses only `cases m`.
*
  * Tactic and proof term
  * `decide`
  * Closes a proposition about concrete values by computing that it is true.
*
  * Tactic and proof term
  * `.trans`, applying a theorem
  * Chains two equations (`a = b` and `b = c` give `a = c`), and gives a proven theorem arguments to fill a proof.
:::

The exercises of this chapter are in the two sections at its end, [Exercises](chapter-01/index.html#ch01-exercises) and [Homework](chapter-01/index.html#ch01-homework), and their solutions are collected in the section [Solutions](chapter-01/index.html#ch01-solutions).

# Exercises
%%%
tag := "ch01-exercises"
number := false
%%%

Each exercise has a paper part and a Lean part. First calculate or argue on paper, then confirm the same content in Lean. The Lean part fills in the `sorry` of a starter file, and a checker confirms your answer.

Installing Lean and getting the practice files are described at the [start of the chapter](chapter-01/index.html). The first two lines below enter the folder `pilot/` and build the chapter modules once. The other two lines are the routine for one exercise: copy the starter file under a new name, edit the copy, and run the checker.

```
cd pilot
lake build
cp -n exercises/01/C01-CALC.lean MyC01Calc.lean
python3 check_exercise.py C01-CALC MyC01Calc.lean
```

`cp -n` does not overwrite an existing file. In PowerShell, replace the copy line with `Copy-Item source destination` and use a new file name that does not exist yet. An unchanged starter fails the check because of `sorry`; with a correct answer the checker prints `C01-CALC PASS`. If the check fails, fix the line that the message points to and check again.

## C01-CALC · Transposing a column
%%%
tag := "C01-CALC"
%%%

Compute the transpose $`τ(D)` of $`D` on paper first. Write its shape and list of rows in `ex1`, and prove the theorem `ex1_check`, which says that `view (transpose D)`, as computed by Lean, equals `ex1`. `ex1` has the same format as the output of `view`: the shape (number of rows, number of columns) and the list of rows.

```
cp -n exercises/01/C01-CALC.lean MyC01Calc.lean
python3 check_exercise.py C01-CALC MyC01Calc.lean
```

[Solution](chapter-01/index.html#sol-C01-CALC)

:::disclosure
Hint · Start with the axes

$`D` is $`3×1`. What is the shape of its transpose, and which entry of $`D` does $`τ(D)[0,j]` read?
:::

## C01-PROBE · Inputs that expose the fake transpose
%%%
tag := "C01-PROBE"
%%%

We test the fake optimization that replaces $`T(T(x))` with $`T(x)`. In §1.6, `twice m` is the value of $`T(T(x))` on the input `m` and `once m` is the value of $`T(x)`, both in the format of `view`. Choose the three inputs below yourself, compute both values for each input on paper first, and write them in `p₁`, `p₂` and `p₃`. The first component of each pair is the value of `once`, the second the value of `twice`.

1. An input `m₁` on which the fake transformation goes unnoticed. Do not use `P` from the text.
1. An input `m₂` that exposes it by shape.
1. An input `m₃` of unchanged shape that exposes it by an entry.

On paper, compare the two values of each pair: the first pair is equal, the second differs in shape, and the third has the same shape but differs in the entries at one pair of coordinates. Explain the differing coordinate with $`τ(m_3)[i,j]=m_3[j,i]`. In Lean, the theorems `probe₁`, `probe₂` and `probe₃` confirm your calculations, and the checker also confirms that each input exposes the fake in the required way.

```
cp -n exercises/01/C01-PROBE.lean MyC01Probe.lean
python3 check_exercise.py C01-PROBE MyC01Probe.lean
```

[Solution](chapter-01/index.html#sol-C01-PROBE)

:::disclosure
Hint · The four statements of §1.5

Which matrices satisfy $`τ(m)=m`? What gives away a matrix that is not square? For a matrix of unchanged shape to be exposed by an entry, at which two coordinates must its entries differ?
:::

## C01-GOAL · Three transpositions
%%%
tag := "C01-GOAL"
%%%

Pick one place to apply Theorem 1.3 (a) and reduce three transpositions to one. On paper, state to which matrix Theorem 1.3 (a) is applied to give $`τ(τ(τ(m)))=τ(m)`; in Lean, prove `transpose_three`.

```
cp -n exercises/01/C01-GOAL.lean MyC01Goal.lean
python3 check_exercise.py C01-GOAL MyC01Goal.lean
```

[Solution](chapter-01/index.html#sol-C01-GOAL)

:::disclosure
Hint · Which matrix?

`transpose_twice` applies to every matrix. To which matrix must you apply it to get the left-hand side of the goal?
:::

## C01-COORD · Reading one coordinate
%%%
tag := "C01-COORD"
%%%

Write step 2 of §1.5 in Lean. The coordinate `(i, j)` of a matrix transposed twice is the same coordinate of the original matrix. Prove the theorem `coordinate`, and explain from the definition of `transpose` why `rfl` closes it.

```
cp -n exercises/01/C01-COORD.lean MyC01Coord.lean
python3 check_exercise.py C01-COORD MyC01Coord.lean
```

[Solution](chapter-01/index.html#sol-C01-COORD)

:::disclosure
Hint · Unfold the definition

What does `(transpose m).entry i j` become when you unfold the definition of `transpose`? And when you unfold it twice?
:::

## C01-VALUE · Three transpositions in an expression
%%%
tag := "C01-VALUE"
%%%

Apply Theorem 1.3 (b) once to obtain a statement about expressions. This is the expression version of [C01-GOAL](chapter-01/index.html#C01-GOAL). On paper, state to which expression Theorem 1.3 (b) is applied to give $`v_ρ(T(T(T(e))))=v_ρ(T(e))`; in Lean, prove `value_three`.

```
cp -n exercises/01/C01-VALUE.lean MyC01Value.lean
python3 check_exercise.py C01-VALUE MyC01Value.lean
```

[Solution](chapter-01/index.html#sol-C01-VALUE)

:::disclosure
Hint · Which expression?

For the left-hand side `value ρ (.trans (.trans e))` of `value_trans_trans` to match the left-hand side of the goal, which expression must stand in place of `e`?
:::

# Homework
%%%
tag := "ch01-homework"
number := false
%%%

The homework extends the language. We add to expressions the scalar multiple $`a·e` with an integer factor. The value of $`a·e` is the matrix of the same shape with every entry multiplied by the integer $`a`. This homework is a thread through the whole book: Chapters 2 and 3 add the error rule for $`a·e`, Chapter 5 the traversal through $`a·e`, Chapter 6 the `scale` instruction, and Chapter 7 the translation of $`a·e`.

The scalar multiple of a matrix is `scaleMatrix`. The homework of later chapters uses this same definition.

```lean
def scaleMatrix (a : Int) (m : Matrix) : Matrix :=
  ⟨m.rows, m.cols, fun i j => a * m.entry i j⟩
```

Each Lean file of the homework defines its own extended language `SExpr` and its value function `svalue`. So that these names do not clash with the declarations of the learner project, each file uses its own namespace (`C01Scale` and so on). Chapter 2 defines its own `SExpr`, which also has addition.

:::disclosure
A shared theorem for later chapters

The second theorem of [C01-SWAP](chapter-01/index.html#C01-SWAP) is in the learner project under the name `transpose_scale`, and the scalar-multiple homework from Chapter 2 on uses it by that name. Open this after you have solved C01-SWAP.

```lean
theorem transpose_scale (a : Int) (m : Matrix) :
    transpose (scaleMatrix a m) = scaleMatrix a (transpose m) := rfl
```
:::

## C01-SCALE · One equation for the value
%%%
tag := "C01-SCALE"
%%%

The `svalue` of the starter file adds a fourth line `.scale` to the three lines of `value`. On paper, write $`v_ρ(a·e)=…` in the style of Definition 1.2. In Lean, write the fourth line, which is left as `sorry`.

```
cp -n exercises/01/C01-SCALE.lean MyC01Scale.lean
python3 check_exercise.py C01-SCALE MyC01Scale.lean
```

[Solution](chapter-01/index.html#sol-C01-SCALE)

:::disclosure
Hint · Model it on the third line

The value of $`a·e` is determined by the value of its child $`e` alone. Write the line in the same form as the third line `.trans`, using `scaleMatrix`, the function that multiplies a matrix by $`a`.
:::

## C01-SWAP · A proof from one coordinate
%%%
tag := "C01-SWAP"
%%%

Transposing a matrix multiplied by $`a` gives the same result as multiplying the transposed matrix by $`a`. On paper, take $`m` of shape $`r×c` and a coordinate $`(i,j)` ($`0≤i<c`, $`0≤j<r`), and compute the shapes of $`τ(a·m)` and $`a·τ(m)` and their entries at $`(i,j)`. In Lean, find which definitions must be unfolded for the same computation, and close the shape law `scale_shape` and `transpose_scale` with `rfl`.

```
cp -n exercises/01/C01-SWAP.lean MyC01Swap.lean
python3 check_exercise.py C01-SWAP MyC01Swap.lean
```

[Solution](chapter-01/index.html#sol-C01-SWAP)

:::disclosure
Hint · Unfold both definitions

Unfold `transpose` and `scaleMatrix` once each. Which anonymous constructor value does each side become?
:::

## C01-ORDER · `T(a·e)` and `a·T(e)`
%%%
tag := "C01-ORDER"
%%%

Show that the two expressions $`T(a·e)` and $`a·T(e)` have the same value in every environment. On paper, let $`m=v_ρ(e)` and use the equation $`τ(a·m)=a·τ(m)` from [C01-SWAP](chapter-01/index.html#C01-SWAP). In Lean, prove `value_trans_scale`. The theorem of C01-SWAP is in the learner project as `transpose_scale`.

```
cp -n exercises/01/C01-ORDER.lean MyC01Order.lean
python3 check_exercise.py C01-ORDER MyC01Order.lean
```

[Solution](chapter-01/index.html#sol-C01-ORDER)

:::disclosure
Hint · Unfold one layer

As in the proof of Theorem 1.3 (b), no case analysis on $`e` is needed. If you unfold `svalue` by one layer on each side, what equation between matrices remains?
:::

## C01-HAND · A hand calculation checked in Lean
%%%
tag := "C01-HAND"
%%%

Compute $`2·A` on paper. Write in `hw4a` the shape and rows of the matrix obtained by doubling every entry of $`A`. Then write in `hw4b` the shape and rows of its transpose $`τ(2·A)`. The format is that of the output of `view` (see [C01-CALC](chapter-01/index.html#C01-CALC)). Lean confirms the calculations with `rfl`.

```
cp -n exercises/01/C01-HAND.lean MyC01Hand.lean
python3 check_exercise.py C01-HAND MyC01Hand.lean
```

[Solution](chapter-01/index.html#sol-C01-HAND)

:::disclosure
Hint · Double each entry

The rows of $`A` are \[−2, −1, 0\], \[1, 2, 3\]. The transpose after doubling equals $`2·τ(A)`, and you read the rows of $`τ(A)` in §1.2.
:::

## C01-ZERO · `0·e` is not a constant
%%%
tag := "C01-ZERO"
%%%

$`0·e` is a zero matrix, but its shape follows the value of $`e`. Show that the transformation replacing $`0·x` with the zero literal `zeroLit` of shape $`1×1` cannot be applied in every environment. In the environment $`ρ_A`, first find on paper the shapes of the values of the two expressions, write them in `hw5a` and `hw5b`, and confirm them with `rfl`. `shape` returns the shape (number of rows, number of columns).

On paper, start from the fact that two values of different shapes are not the same matrix, and argue that, since $`0·x` and `zeroLit` give different results under $`ρ_A`, the transformation cannot be applied in every environment. In an environment where $`x` is a $`1×1` matrix the two results may agree. A correct transformation must give equal values in every environment, so a mismatch in one environment is enough.

```
cp -n exercises/01/C01-ZERO.lean MyC01Zero.lean
python3 check_exercise.py C01-ZERO MyC01Zero.lean
```

[Solution](chapter-01/index.html#sol-C01-ZERO)

:::disclosure
Hint · Where does the shape come from?

Under $`ρ_A`, what is the value of $`x`, and what is its shape? Does the value of a literal depend on the environment?
:::

# Solutions
%%%
tag := "ch01-solutions"
number := false
%%%

## C01-CALC
%%%
tag := "sol-C01-CALC"
%%%

$`D` is $`3×1` with rows \[2\], \[1\], \[0\]. Its transpose is $`1×3`, and $`τ(D)[0,j]=D[j,0]`, so it has the single row \[2, 1, 0\]. `rfl` checks only that the two sides compute to the same value.

```lean -keep
def ex1 : (Nat × Nat) × List (List Int) := ((1, 3), [[2, 1, 0]])

theorem ex1_check : view (transpose D) = ex1 := rfl
```

## C01-PROBE
%%%
tag := "sol-C01-PROBE"
%%%

The first input is a $`1×1` matrix. A $`1×1` matrix is symmetric, unchanged by transposition, so the fake transformation goes unnoticed. Both values are `((1, 1), [[5]])`.

The second input is the $`1×2` matrix \[0, 1\]. Transposed, it becomes the $`2×1` matrix \[0\], \[1\], so the shape of `once` is (2, 1) and that of `twice` is (1, 2); they differ.

The third input is square with $`m_3[0,1]=1` and $`m_3[1,0]=3`. At coordinate (0, 1), `once m₃` has $`τ(m_3)[0,1]=m_3[1,0]=3` and `twice m₃` has $`m_3[0,1]=1`. Both shapes are (2, 2). `rfl` checks that the two components of each pair compute to the values written in `p₁`, `p₂` and `p₃`.

```lean -keep
def m₁ : Matrix := ⟨1, 1, fun _ _ => 5⟩
def m₂ : Matrix := ⟨1, 2, fun _ j => Int.ofNat j.val⟩
def m₃ : Matrix := ⟨2, 2, fun i j => Int.ofNat (3 * i.val + j.val)⟩

def p₁ : ((Nat × Nat) × List (List Int)) × ((Nat × Nat) × List (List Int)) :=
  (((1, 1), [[5]]), ((1, 1), [[5]]))
def p₂ : ((Nat × Nat) × List (List Int)) × ((Nat × Nat) × List (List Int)) :=
  (((2, 1), [[0], [1]]), ((1, 2), [[0, 1]]))
def p₃ : ((Nat × Nat) × List (List Int)) × ((Nat × Nat) × List (List Int)) :=
  (((2, 2), [[0, 3], [1, 4]]), ((2, 2), [[0, 1], [3, 4]]))

theorem probe₁ : (once m₁, twice m₁) = p₁ := rfl

theorem probe₂ : (once m₂, twice m₂) = p₂ := rfl

theorem probe₃ : (once m₃, twice m₃) = p₃ := rfl
```

## C01-GOAL
%%%
tag := "sol-C01-GOAL"
%%%

Applying `transpose_twice` to the matrix `transpose m` gives `transpose (transpose (transpose m)) = transpose m` at once. The first two transpositions on the left are the left-hand side of `transpose_twice`, and the last one is part of the argument `transpose m`. On paper, this is Theorem 1.3 (a) applied to $`τ(m)` instead of $`m`.

```lean -keep
theorem transpose_three (m : Matrix) :
    transpose (transpose (transpose m)) = transpose m := transpose_twice (transpose m)
```

## C01-COORD
%%%
tag := "sol-C01-COORD"
%%%

`(transpose (transpose m)).entry i j` computes to `(transpose m).entry j i` and then to `m.entry i j`. The definition of `transpose` gives the new `entry` as `fun i j => m.entry j i`, and using it twice returns to the original coordinate.

```lean -keep
theorem coordinate (m : Matrix) (i : Fin m.rows) (j : Fin m.cols) :
    (transpose (transpose m)).entry i j = m.entry i j := rfl
```

## C01-VALUE
%%%
tag := "sol-C01-VALUE"
%%%

Apply `value_trans_trans` to the expression `.trans e`. Its left-hand side is `value ρ (.trans (.trans (.trans e)))` and its right-hand side is `value ρ (.trans e)`. On paper, this is Theorem 1.3 (b) applied to $`T(e)` instead of $`e`.

```lean -keep
theorem value_three (ρ : Env) (e : Expr) :
    value ρ (.trans (.trans (.trans e))) = value ρ (.trans e) :=
  value_trans_trans ρ (.trans e)
```

## C01-SCALE
%%%
tag := "sol-C01-SCALE"
%%%

The paper equation is $`v_ρ(a·e)=a·v_ρ(e)`. The value of $`a·e` is determined by the value of its child $`e` alone, so its line has the same form as that of transposition. In Lean, $`a·v_ρ(e)` is `scaleMatrix a (svalue ρ e)`. The line makes one recursive call on the child, so the definition is still structural recursion.

```lean -keep
namespace C01Scale

inductive SExpr where
  | lit (matrix : Matrix)
  | var (name : String)
  | trans (child : SExpr)
  | scale (a : Int) (child : SExpr)

def svalue (ρ : Env) : SExpr → Matrix
  | .lit m => m
  | .var x => ρ x
  | .trans e => transpose (svalue ρ e)
  | .scale a e => scaleMatrix a (svalue ρ e)

end C01Scale
```

## C01-SWAP
%%%
tag := "sol-C01-SWAP"
%%%

The left side $`τ(a·m)` has shape $`c×r`, because $`a·m` is $`r×c` and transposition swaps the axes. The right side $`a·τ(m)` is also $`c×r`, because $`τ(m)` is $`c×r` and multiplying by $`a` keeps the shape. At coordinate $`(i,j)` the left entry is $`(a·m)[j,i]=a·m[j,i]` and the right entry is $`a·τ(m)[i,j]=a·m[j,i]`. The two entries are equal.

In Lean, unfolding `transpose` and `scaleMatrix` turns both sides into `⟨m.cols, m.rows, fun i j => a * m.entry j i⟩`, so `rfl` closes the goal. The shape law `scale_shape` is also `rfl`, because the two axis fields of `scaleMatrix` are those of `m`.

```lean -keep
namespace C01Swap

theorem scale_shape (a : Int) (m : Matrix) : shape (scaleMatrix a m) = shape m := rfl

theorem transpose_scale (a : Int) (m : Matrix) :
    transpose (scaleMatrix a m) = scaleMatrix a (transpose m) := rfl

end C01Swap
```

## C01-ORDER
%%%
tag := "sol-C01-ORDER"
%%%

Unfolding the definition, `svalue ρ (.trans (.scale a e))` is `transpose (scaleMatrix a (svalue ρ e))` and `svalue ρ (.scale a (.trans e))` is `scaleMatrix a (transpose (svalue ρ e))`. This is exactly the conclusion of `transpose_scale` for the matrix `svalue ρ e`. It is the same as taking $`m=v_ρ(e)` on paper and using $`τ(a·m)=a·τ(m)`. No case analysis on $`e` is needed, for the same reason as in Theorem 1.3 (b).

```lean -keep
namespace C01Order

inductive SExpr where
  | lit (matrix : Matrix)
  | var (name : String)
  | trans (child : SExpr)
  | scale (a : Int) (child : SExpr)

def svalue (ρ : Env) : SExpr → Matrix
  | .lit m => m
  | .var x => ρ x
  | .trans e => transpose (svalue ρ e)
  | .scale a e => scaleMatrix a (svalue ρ e)

theorem value_trans_scale (ρ : Env) (a : Int) (e : SExpr) :
    svalue ρ (.trans (.scale a e)) = svalue ρ (.scale a (.trans e)) :=
  transpose_scale a (svalue ρ e)

end C01Order
```

## C01-HAND
%%%
tag := "sol-C01-HAND"
%%%

Doubling the rows \[−2, −1, 0\], \[1, 2, 3\] of $`A` gives \[−4, −2, 0\], \[2, 4, 6\]. The shape is $`2×3`. The transpose is $`3×2` and $`τ(2·A)[i,j]=(2·A)[j,i]`, so its rows are \[−4, 2\], \[−2, 4\], \[0, 6\]. By [C01-SWAP](chapter-01/index.html#C01-SWAP) this equals $`2·τ(A)`, and the rows of $`τ(A)` are \[−2, 1\], \[−1, 2\], \[0, 3\].

```lean -keep
def hw4a : (Nat × Nat) × List (List Int) := ((2, 3), [[-4, -2, 0], [2, 4, 6]])
def hw4b : (Nat × Nat) × List (List Int) := ((3, 2), [[-4, 2], [-2, 4], [0, 6]])

theorem two_times_A : view (scaleMatrix 2 A) = hw4a := rfl

theorem transpose_two_times_A : view (transpose (scaleMatrix 2 A)) = hw4b := rfl
```

## C01-ZERO
%%%
tag := "sol-C01-ZERO"
%%%

Under $`ρ_A` the value of $`x` is $`A`, which is $`2×3`. $`0·x` keeps the shape and multiplies every entry by 0, so it is a zero matrix of shape (2, 3). The value of `zeroLit` is the literal itself, with shape (1, 1). The shapes (2, 3) and (1, 1) differ, so the values differ. Here we use the remark of §1.1 that two zero matrices, all of whose entries are 0, are still different matrices when their shapes differ.

```lean -keep
namespace C01Zero

inductive SExpr where
  | lit (matrix : Matrix)
  | var (name : String)
  | trans (child : SExpr)
  | scale (a : Int) (child : SExpr)

def svalue (ρ : Env) : SExpr → Matrix
  | .lit m => m
  | .var x => ρ x
  | .trans e => transpose (svalue ρ e)
  | .scale a e => scaleMatrix a (svalue ρ e)

def zeroLit : SExpr := .lit ⟨1, 1, fun _ _ => 0⟩

def hw5a : Nat × Nat := (2, 3)
def hw5b : Nat × Nat := (1, 1)

theorem zero_shape : shape (svalue ρA (.scale 0 (.var "x"))) = hw5a := rfl

theorem lit_shape : shape (svalue ρA zeroLit) = hw5b := rfl

end C01Zero
```

```lean -show
end Chapter01
```
