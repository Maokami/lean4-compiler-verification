import VersoManual
import ToyJaxBook.Disclosure

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Matrices, Expressions, and Their Values" =>
%%%
tag := "ch01"
file := "chapter-01"
%%%

:::chapterGuide
*In this chapter.* Tell an expression apart from the value it computes, compute values by hand, and prove on paper and in Lean that transposing twice gives back every input.

*Prerequisites.* Chapter 0.

*Next.* Chapter 2 adds matrix addition, which can fail, and decides which error an expression reports.
:::

*Lean 4* · [The Lean file of this chapter](lean/Ch01.html) · [All Lean sources](lean/index.html) · Module `Chapter01` · 10 exercises & homework (`C01-CALC`–`C01-ZERO`)

:::keyTerms
Term :: Symbol / Lean :: Meaning :: First use
Matrix :: $`m`, `Matrix` :: Structure holding `rows`, `cols`, and `entry : Fin rows → Fin cols → Int` :: §1.1, §1.6
Shape :: $`r×c`, `shape` :: Pair `(m.rows, m.cols)` of dimensions independent of the entries :: §1.1
Transpose :: $`τ(m)`, `transpose` :: Matrix of swapped shape $`c×r` reading entry $`(j,i)` at $`(i,j)` :: §1.2
Expression tree :: $`e`, `Expr` :: Syntax tree built from constructors `.lit`, `.var`, and `.trans` :: §1.3, §1.7
Environment :: $`ρ`, `Env` :: Function `String → Matrix` supplying a matrix for every input name :: §1.3
:::

An array compiler rewrites a program many times before the program runs, and it does so without seeing the inputs. Suppose it receives the expression $`T(T(x))`, where $`T` means “transpose” and $`x` names an input, and it would like to output just $`x`.

*May a compiler delete two transposes before it knows the input?*

Trying a few inputs cannot settle the question, because a wrong rewrite may pass every test we happen to choose. In this chapter we separate an expression from the value it computes, define that value by three equations, and prove on paper and in Lean that $`T(T(e))` and $`e` have the same value for every input.

:::figureDiagram "ch01-syntax-transpose"
Separating the syntax expression tree `T(T(x))` from its semantic matrix value `τ(τ(A)) = A` and coordinate round-trip `(i, j) ↦ (j, i) ↦ (i, j)`.
:::

:::table +header
*
  * Aspect
  * Syntax (`Expr` expression tree)
  * Semantics (`Matrix` value under `value ρ`)
*
  * What it represents
  * Program structure manipulated by the compiler before execution
  * Concrete mathematical matrix computed once an environment $`ρ` is fixed
*
  * Double transpose
  * $`T(T(e)) \neq e` (two extra `.trans` constructors remain on the tree)
  * $`\tau(\tau(m)) = m` (identical shape and identical entry at every coordinate)
*
  * Shape before running
  * Variable leaf $`x` has *no* shape of its own until $`ρ` supplies $`ρ(x)`
  * Every `Matrix` carries fixed `(rows, cols)` dimensions
*
  * What a wrong pass breaks
  * Dropping one `T` (`T(T(x)) → T(x)`) produces valid syntax with wrong meaning
  * `fakeTranspose` (§1.8) preserves output shape $`c×r` while zeroing every entry
:::

```lean -show
namespace Chapter01
```

# Matrices and shapes
%%%
tag := "matrices-and-shapes"
%%%

A matrix $`m` has a number of rows $`r`, a number of columns $`c`, and an integer $`m[i,j]` at every coordinate $`(i,j)` of natural numbers with $`i<r` and $`j<c`. Indices count from 0, so $`m[1,0]` is the first entry of the second row. The pair $`r×c` is the *shape* of $`m`. Two matrices are equal when they have the same shape and the same entry at every coordinate. All entries in the book are integers.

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

Let us rebuild the rows of the table from the rules. Two entries of $`A` are

$$`A[0,0]=3·0+0−2=−2,\qquad A[1,2]=3·1+2−2=3.`

The first row, at $`j=0,1,2`, is $`−2,−1,0`, and the second row is $`1,2,3`. $`D` has one column, with $`D[0,0]=2`, $`D[1,0]=1` and $`D[2,0]=0`. The shape is information separate from the entries. Section 1.8 meets matrices with no entries at all, which differ only in their shapes.

# Transposition by hand
%%%
tag := "transpose-by-hand"
%%%

The *transpose* of a matrix swaps its rows and columns. If $`m` is $`r×c`, its transpose $`τ(m)` is $`c×r`, and its entry at $`(i,j)` is the entry of $`m` at the swapped coordinate $`(j,i)`. Let us read $`τ(A)` one coordinate at a time. Since $`A` is $`2×3`, the transpose is $`3×2`, with $`i<3` and $`j<2`.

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

So the rows of $`τ(A)` are \[−2, 1\], \[−1, 2\], \[0, 3\]. Transposing once more restores the shape $`2×3`, and coordinate $`(i,j)` reads $`(j,i)` of $`τ(A)`. For example, $`τ(τ(A))[0,1]` is $`τ(A)[1,0]=−1`, and $`τ(τ(A))[1,0]` is $`τ(A)[0,1]=1`. Reading all six coordinates gives back the rows of $`A`.

Following a single entry shows the same thing. The 1 in the second row and first column of $`A` moves to the first row and second column of $`τ(A)`, and the second transpose puts it back: $`(1,0)→(0,1)→(1,0)`. For $`D`, the transpose is $`1×3` with $`τ(D)[0,j]=D[j,0]`, so its row is \[2, 1, 0\]. Transposing once more returns the $`3×1` column $`D`.

We collect the words of the last two sections in a definition.

*Definition 1.1 (Matrix, shape, transpose).* A matrix $`m` of shape $`r×c` gives an integer $`m[i,j]` for all natural numbers $`i<r` and $`j<c`. Its transpose $`τ(m)` is the matrix of shape $`c×r` with $`τ(m)[i,j]=m[j,i]`.

The definition hides a condition: the swapped coordinate $`(j,i)` must be a coordinate of $`m`. The next lemma says that it always is.

*Lemma 1.2 (Coordinates of the transpose).* If $`(i,j)` is a coordinate of $`τ(m)`, then $`(j,i)` is a coordinate of $`m`, and $`τ(m)[i,j]=m[j,i]`.

_Proof._ Let $`m` be $`r×c`. Then $`τ(m)` is $`c×r`, so $`i<c` and $`j<r`. These are exactly the conditions for $`(j,i)` to be a coordinate of $`m`. The equation is Definition 1.1. □

The lemma is small, but the proof in §1.5 uses it twice.

# Expressions and environments
%%%
tag := "expressions-and-environments"
%%%

A compiler receives not the result of a computation but a text that describes it. To notice that two transposes stand next to each other, it must read the form of an expression, so we write expressions as data. This chapter has three kinds of expression. A *literal* $`⟨m⟩` holds a matrix $`m`, a *variable* $`x` is a name, and a transposition $`T(e)` means “transpose the expression $`e`”. Drawn as a tree, $`T(T(x))` looks like this.

```
T
└─ T
   └─ x
```

An expression is a finite tree, and its value is the result of reading the tree. Chapter 4 rewrites such trees, so we keep the tree and not only its value. From values alone we could check that $`T(T(x))` and $`x` agree on some input, but we could not see the two transposes in $`T(T(x))`. Trees and values also differ in the other direction. The literal $`⟨A⟩` and the variable $`x` are different trees, even when the input for $`x` is $`A` and both produce the value $`A`.

The expression does not say which matrix the name $`x` stands for. An *environment* gives matrices to names.

*Definition 1.3 (Expressions and environments).* An expression is a finite tree built by $`e ::= ⟨m⟩ \mid x \mid T(e)`, where $`m` is a matrix and $`x` is a name. An environment $`ρ` is a function that gives one matrix to every name.

A name has no shape of its own; it gets one when an environment fixes its matrix. We use two environments throughout the book. $`ρ_A` gives $`A` to $`x` and $`D` to every other name, and $`ρ_D` gives $`D` to every name. This chapter uses only the name $`x`, while Chapter 2 onward also uses $`y`. The next table lists a few expressions, each with a reading of its tree.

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
tag := "value-of-an-expression"
%%%

The value of an expression is computed from the leaves of its tree up to the root. The value of a literal is its matrix, and the value of a variable is the matrix that the environment gives it. The value of a transposition is the transpose of its child's value.

*Definition 1.4 (Value of an expression).* The value $`v_ρ(e)` of an expression $`e` in an environment $`ρ` is defined by three equations.

$$`v_ρ(⟨m⟩)=m,\qquad v_ρ(x)=ρ(x),\qquad v_ρ(T(e))=τ(v_ρ(e))`

Read the third equation as “to find the value of $`T(e)`, compute the value of $`e`, then transpose it.” For $`T(T(x))` in $`ρ_A`, the outer $`T` needs the value of $`T(x)`, which needs the value of $`x`. The computation starts at the leaf and climbs one layer at a time.

$$`v_{ρ_A}(T(T(x)))=τ(v_{ρ_A}(T(x)))=τ(τ(v_{ρ_A}(x)))=τ(τ(A))=A`

The same computation for each subexpression and both environments gives the table below.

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

The definition makes one deliberate simplification: every expression has a value. Chapter 2 adds addition, which fails when the shapes of its two sides differ. There the value becomes a result that may be an error.

One more point matters for the next section. $`v_ρ(T(e))` depends only on the value $`v_ρ(e)`, not on what kind of tree $`e` is. Whether $`e` is a variable or ten layers of transposes, its value is a single matrix.

# Two transposes cancel
%%%
tag := "two-transposes-cancel"
%%%

We can now state the answer to the question of the chapter. Part (a) is about matrices and part (b) about expressions, and (b) follows from (a).

:::annotatedFormula
$`v_\rho(T(T(e))) \;=\; \tau(v_\rho(T(e))) \;=\; \tau(\tau(v_\rho(e))) \;=\; v_\rho(e)`

*Syntax-to-semantics step (`value_trans` twice)*: peels off the two outer `.trans` constructors on the expression tree and turns them into two applications of matrix transposition $`\tau`.

*Semantic core (`transpose_twice`)*: whatever expression tree $`e` is, $`m = v_\rho(e)` is a single matrix whose dimensions swap twice ($`r\times c \mapsto c\times r \mapsto r\times c`) and whose entry function swaps arguments twice ($`f\ i\ j \mapsto f\ j\ i \mapsto f\ i\ j`).
:::

*Proof strategy.* Split Theorem 1.5 into a pure matrix law (a) and an expression corollary (b). For (a), decompose the arbitrary matrix `m` into its three fields `⟨rows, cols, entry⟩` with `cases m`; unfolding `transpose` twice restores `rows`, `cols`, and `fun i j => entry i j` by definitional reduction (`rfl`). Notice that no induction on `e` is needed for (b): because `value ρ (.trans e)` is compositional — depending only on the single matrix `value ρ e` rather than the internal syntax of `e` — rewriting twice with `value_trans` reduces (b) directly to (a).

*Theorem 1.5 (Two transposes cancel).* (a) For every matrix $`m`, $`τ(τ(m))=m`. (b) For every environment $`ρ` and every expression $`e`, $`v_ρ(T(T(e)))=v_ρ(e)`.

Two matrices are equal when their shapes are equal and their entries agree at every coordinate. The proof of (a) therefore has two steps.

_Proof of (a), step 1: the shape comes back._ If $`m` is $`r×c`, then $`τ(m)` is $`c×r`, and $`τ(τ(m))` is $`r×c` again.

_Step 2: the entries come back._ Take a coordinate $`(i,j)` of $`m`. Lemma 1.2, applied first to $`τ(m)` and then to $`m`, gives the two equations

$$`τ(τ(m))[i,j]=τ(m)[j,i]=m[i,j]`

and guarantees that each coordinate on the way exists. The coordinate travels $`(i,j)→(j,i)→(i,j)` and returns. Equal shapes and equal entries give $`τ(τ(m))=m`. □

The six coordinates of $`A` that we read in §1.2 are one instance of this proof. The proof never used the entries of $`A`, only its shape and the definition of $`τ`. It therefore reads the same for $`D` and for a matrix with a million entries.

_Proof of (b)._ Fix $`ρ` and $`e`, and let $`m=v_ρ(e)`. However large the tree $`e` is, $`m` is a single matrix. The third equation of Definition 1.4, used twice, and part (a) give

$$`v_ρ(T(T(e)))=τ(v_ρ(T(e)))=τ(τ(v_ρ(e)))=τ(τ(m))=m`

and $`m` is $`v_ρ(e)`. □

The proof of (b) needs neither a case analysis on the form of $`e` nor induction on $`e`. It uses only the fact from §1.4 that the value of $`T(e)` depends on the value of $`e` alone. So the answer to the question of the chapter is yes. Without knowing the input, a compiler may replace $`T(T(e))` by $`e`, and it may apply the theorem again to the result. $`T(T(T(T(x))))` has the value of $`T(T(x))`, which has the value of $`x`. Three layers reduce only to one, since $`T(T(T(e)))` has the value of $`T(e)`. Exercises [C01-GOAL](chapter-01/index.html#C01-GOAL) and [C01-VALUE](chapter-01/index.html#C01-VALUE) prove this for matrices and for expressions.

# Matrices and transposition in Lean
%%%
tag := "matrices-in-lean"
%%%

We now move the definitions of §1.1 and §1.2 into Lean, with the tools of Chapter 0. A matrix is a structure with three fields: the number of rows, the number of columns, and a function `entry` that returns the integer at a coordinate.

```lean
structure Matrix where
  rows : Nat
  cols : Nat
  entry : Fin rows → Fin cols → Int
```

`Fin n` is the type of natural numbers less than $`n`. A value `i : Fin n` holds a natural number `i.val` together with a proof of `i.val < n`. The two coordinates of `entry` have the types `Fin rows` and `Fin cols`, so `entry` is only ever applied to coordinates in range. The condition $`i<r` and $`j<c` of Definition 1.1 has become part of the type. A numeral is a different matter: Lean reads `(5 : Fin 3)` modulo 3, as `2`, without an error. A list of rows could hold rows of different lengths; this structure cannot. Its shape is read directly from two fields, and Chapter 2 records those fields in its errors.

Transposition and shape take one line each. `fun i j => …` is a function written without a name. Here it takes a coordinate of the transpose and reads the swapped coordinate of `m`, as in Definition 1.1.

```lean
def transpose (m : Matrix) : Matrix :=
  ⟨m.cols, m.rows, fun i j => m.entry j i⟩
```

```lean
def shape (m : Matrix) : Nat × Nat := (m.rows, m.cols)
```

Lean cannot print a `Matrix` as it is, because `entry` is a function. `toRows` reads every row index and column index in turn and builds a list of lists of integers. `view` pairs that list with the shape.

```lean
def toRows (m : Matrix) : List (List Int) :=
  (List.finRange m.rows).map fun i => (List.finRange m.cols).map (m.entry i)
```

```lean
def view (m : Matrix) : (Nat × Nat) × List (List Int) := (shape m, toRows m)
```

$`A` and $`D` are `sample` and `column` below. `sample` turns `3 * i.val + j.val` into an integer with `Int.ofNat` before it subtracts 2.

```lean
def sample : Matrix :=
  ⟨2, 3, fun i j => Int.ofNat (3 * i.val + j.val) - 2⟩
```

```lean
def column : Matrix :=
  ⟨3, 1, fun i _ => 2 - Int.ofNat i.val⟩
```

The order matters. If we subtract in the natural numbers first, as `natSample` does, $`0−2` becomes 0, and the first row comes out as \[0, 0, 0\]. Lean builds the wrong matrix without complaint, so read a few entries with `#eval view …` whenever you define a matrix.

```lean (name := natSub)
def natSample : Matrix := ⟨2, 3, fun i j => Int.ofNat (3 * i.val + j.val - 2)⟩

#eval view natSample
```

```leanOutput natSub
((2, 3), [[0, 0, 0], [1, 2, 3]])
```

This is a good moment to run the file of this chapter once. In the practice folder (see the [preface](preface/index.html#preface-setup)), `lake env lean Chapter01/Core.lean` prints the expected outputs of the chapter in order, starting with the line above.

```lean (name := matrices)
def A : Matrix := sample
def D : Matrix := column
```

Lemma 1.2 is `transpose_entry`. The two sides are the same term once `transpose` is unfolded, so `rfl` proves it. The condition on coordinates has moved into the types: `i : Fin m.cols` and `j : Fin m.rows` are exactly the coordinates of `transpose m`.

```lean
theorem transpose_entry (m : Matrix) (i : Fin m.cols) (j : Fin m.rows) :
    (transpose m).entry i j = m.entry j i := by
  rfl
```

Theorem 1.5 (a) is `transpose_twice`. In Chapter 0, `cases s` took a pair apart into its two components. Here `cases m` takes the structure `m` apart into its three fields, which we name `r`, `c` and `f`.

```lean
theorem transpose_twice (m : Matrix) : transpose (transpose m) = m := by
  cases m with
  | mk r c f => rfl
```

The table shows the goal before and after `cases m`. Lean writes a structure value with its field names, as `{ rows := r, … }`.

:::table +header
*
  * Point in the proof
  * Assumptions
  * Goal
*
  * After `by`
  * `m : Matrix`
  * `⊢ transpose (transpose m) = m`
*
  * After `cases m`
  * `r c : Nat`, `f : Fin r → Fin c → Int`
  * `⊢ transpose (transpose { rows := r, cols := c, entry := f }) = { rows := r, cols := c, entry := f }`
:::

After `cases m`, both sides compute to the same structure, and `rfl` checks both steps of the paper proof at once. Swapping twice puts `r` and `c` back in place, which is step 1. The entry function becomes `fun i j => f i j`, which Lean identifies with `f`, and that is step 2. Section 1.8 explains why `rfl` alone, without `cases m`, would also be accepted.

# Expressions and values in Lean
%%%
tag := "values-in-lean"
%%%

The three forms of Definition 1.3 become the three constructors of an inductive type `Expr`. A child of `trans` is again an `Expr`, so finite trees of any size can be built. An environment is a function from names to matrices, and `abbrev` gives this type the short name `Env`.

```lean (name := Expr)
inductive Expr where
  | lit (matrix : Matrix)
  | var (name : String)
  | trans (child : Expr)
```

```lean (name := Env)
abbrev Env := String → Matrix
```

The three equations of Definition 1.4 become the three lines of `value`. Pattern matching chooses the line by the constructor that built the expression. The third line calls `value` on the child, so the definition is structural recursion and Lean sees that it terminates. Each equation is also a theorem. Its proof is `rfl` written directly after `:=`, without `by`: a *proof term*, a term whose type is the proposition.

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

As in Chapter 0, a constructor can be written with a leading dot when Lean knows the type. `.trans (.var "x")` is short for `Expr.trans (Expr.var "x")`. The environments $`ρ_A` and $`ρ_D` come from one function `inputs`. It gives its first argument to the name `"x"` and its second argument to every other name.

```lean (name := inputs)
def inputs (x y : Matrix) : Env :=
  fun name => if name == "x" then x else y

def ρA : Env := inputs A D
def ρD : Env := inputs D D
```

The expression `doubleT` is $`T(T(x))`. Its values in the two environments are the last row of the table in §1.4.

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

These are values in two environments only. Theorem 1.5 (b) covers every environment, and its Lean proof follows the chain of equations in §1.5. We rewrite twice with `value_trans`, the third equation, and then once with part (a). The paper's $`m=v_ρ(e)` is `value ρ e` in Lean.

```lean (name := value_trans_trans)
theorem value_trans_trans (ρ : Env) (e : Expr) :
    value ρ (.trans (.trans e)) = value ρ e := by
  rw [value_trans, value_trans, transpose_twice]
```

The table follows the goal through the three rewrites. Lean displays `.trans (.trans e)` as `e.trans.trans`; it is the same expression.

:::table +header
*
  * Stage
  * Goal
  * Equality on paper
*
  * Start
  * `⊢ value ρ e.trans.trans = value ρ e`
  * $`v_ρ(T(T(e)))=v_ρ(e)`
*
  * After the first `value_trans`
  * `⊢ transpose (value ρ e.trans) = value ρ e`
  * $`v_ρ(T(T(e)))=τ(v_ρ(T(e)))`
*
  * After the second `value_trans`
  * `⊢ transpose (transpose (value ρ e)) = value ρ e`
  * $`τ(v_ρ(T(e)))=τ(τ(v_ρ(e)))`
*
  * After `transpose_twice`
  * `⊢ value ρ e = value ρ e`, closed by `rfl`
  * $`τ(τ(m))=m`, Theorem 1.5 (a)
:::

The first rewrite acts on the outermost match of the pattern `value ?ρ (.trans ?e)`, where `?e` is `.trans e`. The new goal still contains `value ρ e.trans`, so the same equation applies a second time. The remark of §1.4 is visible here as well. The third line of `value` mentions only `value ρ e`, so the proof needs no case analysis on `e`.

# Going further
%%%
tag := "ch01-going-further"
%%%

The main line of the chapter is complete. This section collects three side topics: inputs that expose a wrong rewrite, matrices with no entries, and what `cases m` contributes to the proof of `transpose_twice`.

## Inputs that expose a fake optimization
%%%
tag := "fake-transpose"
%%%

Suppose a fake optimization replaces $`T(T(x))` with $`T(x)`, deleting only one transpose. It would be correct only if $`τ(m)=m` held for every input $`m`. We test it on three inputs. Besides $`A` we use two $`2×2` matrices. $`P[i,j]=i+j`, so the rows of $`P` are \[0, 1\], \[1, 2\]. $`Q[i,j]=2i+j`, so the rows of $`Q` are \[0, 1\], \[2, 3\].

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

Testing with $`P` alone would let the fake optimization pass, because $`P[i,j]=P[j,i]` makes its two values equal. On $`A` the two values differ in shape, and on $`Q` they have the same shape but differ in one entry. Theorem 1.5 explains all three rows. If the fake optimization were correct, part (b) would force $`τ(m)=m` for every $`m`. That fails for every matrix that is not square, and for the square matrix $`Q` because $`Q[0,1]=1` differs from $`τ(Q)[0,1]=Q[1,0]=2`. One counterexample refutes a transformation, but no number of passing inputs proves one.

In Lean, `twice m` is the value of $`T(T(x))` in the environment that gives `m` to every name, and `once m` is the value of $`T(x)`. Each output line is one row of the table.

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

The command `#guard` turns such observations into checks. It evaluates a Boolean expression when Lean checks the file, and it reports an error if the value is `false`. The three lines below pass without output. `.1` and `.2` are the shape and the rows.

```lean
#guard once P == twice P
#guard (once A).1 != (twice A).1
#guard (once Q).1 == (twice Q).1 && (once Q).2 != (twice Q).2
```

## Matrices with no entries
%%%
tag := "empty-matrices"
%%%

A shape may have zero rows or zero columns. Predict whether each statement is true before reading on.

1. For every matrix $`m`, $`τ(m)` and $`m` have the same shape.
1. For every square matrix $`m`, $`τ(m)=m`.
1. The two matrices with no entries, $`Z_{0×3}` and $`Z_{3×0}`, are equal.
1. $`τ(τ(m))=m` holds even for matrices with no entries.

Only the fourth is true. $`A` refutes the first and $`Q` the second. The third fails because the shapes $`0×3` and $`3×0` differ, although neither matrix has an entry. The fourth holds because step 2 of the proof has no coordinate to check, while step 1 still restores the shape. Concretely, $`τ(Z_{0×3})=Z_{3×0}` and $`τ(Z_{3×0})=Z_{0×3}`.

In Lean, the entry function of a matrix with zero rows must accept a value of `Fin 0`, and there is no such value. `i.elim0` says that from such a value anything follows. The last line below computes $`τ(Z_{0×3})`.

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

As lists of rows, $`Z_{0×3}` and $`Z_{0×0}` are both the empty list; only their shapes tell them apart. This is why §1.1 insisted that the shape is information separate from the entries.

## What `cases m` contributes
%%%
tag := "structure-equality"
%%%

Lean also accepts `rfl` for `transpose_twice` without `cases m`. It treats a structure value rebuilt from its own fields as equal to the original. We keep `cases m` so that one line of Lean matches the step “write $`m` by its fields” of the paper proof. The step “equal shapes and equal entries give equal matrices” is therefore not a lemma that Lean uses here. Stating it as a lemma would need the equations for `rows` and `cols` first. Before them, the two `entry` functions do not even have the same type.

# Summary
%%%
tag := "ch01-summary"
number := false
%%%

The numbered definitions and theorems of this chapter:

:::table +header
*
  * Number
  * Statement
  * Lean name
*
  * Definition 1.1
  * Matrix, shape and transpose
  * `Matrix`, `shape`, `transpose`
*
  * Lemma 1.2
  * The entry of the transpose at $`(i,j)` is the entry at $`(j,i)`.
  * `transpose_entry`
*
  * Definition 1.3
  * Expressions and environments
  * `Expr`, `Env`
*
  * Definition 1.4
  * Value of an expression
  * `value`
*
  * Theorem 1.5
  * Two transposes cancel, (a) for matrices and (b) for expressions.
  * `transpose_twice`, `value_trans_trans`
:::

The Lean constructs used in this chapter, in the order of the sections:

:::table +header
*
  * Construct
  * What it does
*
  * `Fin n`, `i.val`
  * The natural numbers less than `n`; `i.val` is the number inside `i`, and it is less than `n`.
*
  * `Int`, `Int.ofNat`
  * The integers; turn a natural number into an integer before subtracting.
*
  * `fun x => …`
  * Write a function without a name, such as the entry function of a matrix.
*
  * A structure with a function field
  * Store data that is computed on demand, such as `entry`; `#eval` needs a conversion such as `view` to print it.
*
  * `cases m with | mk r c f`
  * Take a structure apart into its named fields.
*
  * `abbrev`, `.trans (.var "x")`
  * Seen in Chapter 0: give a type a short name; write a constructor with a leading dot when the type is known.
*
  * `#guard`
  * Check a Boolean expression when the file is checked.
*
  * `i.elim0`
  * Use a value of `Fin 0`, which cannot exist, to build anything.
:::

::::proofExercise "Board exercise — Odd vs even transpose towers and refuting a shape-only test"
1. Using Theorem 1.5 (b) alone (without induction on `e`), reduce $`v_\rho(T^5(e))` to the smallest equivalent expression and explain why it cannot simplify to $`v_\rho(e)` on $`A` ($`2\times 3`). 2. Suppose a broken pass `diagKeep` transposes $`r\times c` to $`c\times r` by keeping entries where $`i = j` and writing $`0` elsewhere. Give one $`2\times 2` matrix that passes a shape test *and* diagonal test yet refutes `diagKeep(diagKeep(m)) = m`.

1. Grouping adjacent pairs from the outside gives $`v_\rho(T(T(T(T(T(e)))))) = v_\rho(T(T(T(e)))) = v_\rho(T(e))`. On $`\rho_A` with $`e = x`, $`v_{\rho_A}(T(x)) = \tau(A)` has shape $`3\times 2`, whereas $`v_{\rho_A}(x) = A` has shape $`2\times 3 \neq 3\times 2`.
2. Take the $`2\times 2` matrix $`M` with rows $`[1, 5]` and $`[0, 2]`. Its shape is $`2\times 2` before and after `diagKeep`, and its diagonal entries $`1` and $`2` survive, yet the off-diagonal entry $`M[0,1] = 5` is overwritten with $`0`, so applying `diagKeep` twice gives rows $`[1, 0], [0, 2] \neq M`. Only checking every coordinate $`(i, j)` guarantees Theorem 1.5!
::::

# Further reading
%%%
tag := "ch01-further"
number := false
%%%

* The companion textbook _Programming Languages_, online edition, [Chapter 1, “Arithmetic Expressions”](https://maokami.github.io/programming-languages/chapter-01/index.html) (read 2026-12-17). It writes integer expressions as trees and reads their values by recursion, the design that this chapter carries over to matrices.
* Mathlib, the mathematics library of Lean, represents a matrix as a function whose row and column indices are types. Its theorem `Matrix.transpose_transpose` in the module `Mathlib.LinearAlgebra.Matrix.Defs` ([documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/Defs.html#Matrix.transpose_transpose), read 2026-12-17) is Theorem 1.5 (a). This chapter keeps the shape as two fields instead, because Chapter 2 stores it in its errors.
* Jeremy Avigad, Leonardo de Moura, Soonho Kong and Sebastian Ullrich, _Theorem Proving in Lean 4_, online edition for Lean 4, the chapter [“Structures and Records”](https://lean-lang.org/theorem_proving_in_lean4/Structures-and-Records/).

# Exercises
%%%
tag := "ch01-exercises"
number := false
%%%

Each exercise has a paper part and a Lean part. First calculate or argue on paper, then fill in the `sorry` of a starter file. Copy the starter file under a new name, edit the copy, and run the check command. An unchanged starter file fails because of `sorry`; a correct answer prints a line that ends with PASS. The two lines below enter the practice folder and build it once; each problem then gives its own copy and check lines.

```
cd pilot
lake build
```

`cp -n` does not overwrite an existing file. In PowerShell, replace the copy line with `Copy-Item source destination` and use a new file name.

## C01-CALC · Transposing a column ★
%%%
tag := "C01-CALC"
%%%

Compute the transpose $`τ(D)` of $`D` on paper first. Write its shape and list of rows in `ex1`, and prove the theorem `ex1_check`, which says that `view (transpose D)`, as computed by Lean, equals `ex1`. `ex1` has the same format as the output of `view`: the shape (number of rows, number of columns) and the list of rows.

```
cp -n exercises/01/C01-CALC.lean MyC01Calc.lean
python3 check_exercise.py C01-CALC MyC01Calc.lean
```

Hint: $`D` is $`3×1`. What is the shape of its transpose, and which entry of $`D` does $`τ(D)[0,j]` read?

[Solution ↓](chapter-01/index.html#sol-C01-CALC)

## C01-PROBE · Inputs that expose the fake transpose ★
%%%
tag := "C01-PROBE"
%%%

We test the fake optimization that replaces $`T(T(x))` with $`T(x)`. In §1.8, `twice m` is the value of $`T(T(x))` on the input `m` and `once m` is the value of $`T(x)`, both in the format of `view`. Choose the three inputs below yourself, compute both values for each input on paper first, and write them in `p₁`, `p₂` and `p₃`. The first component of each pair is the value of `once`, the second the value of `twice`.

1. An input `m₁` on which the fake transformation goes unnoticed. Do not use `P` from the text.
1. An input `m₂` that exposes it by shape.
1. An input `m₃` of unchanged shape that exposes it by an entry.

On paper, compare the two values of each pair: the first pair is equal, the second differs in shape, and the third has the same shape but differs in the entries at one pair of coordinates. Explain the differing coordinate with $`τ(m_3)[i,j]=m_3[j,i]`. In Lean, the theorems `probe₁`, `probe₂` and `probe₃` confirm your calculations, and the check command also confirms that each input exposes the fake in the required way.

```
cp -n exercises/01/C01-PROBE.lean MyC01Probe.lean
python3 check_exercise.py C01-PROBE MyC01Probe.lean
```

Hint: which matrices satisfy $`τ(m)=m`? What gives away a matrix that is not square? For a matrix of unchanged shape to be exposed by an entry, at which two coordinates must its entries differ?

[Solution ↓](chapter-01/index.html#sol-C01-PROBE)

## C01-GOAL · Three transpositions ★
%%%
tag := "C01-GOAL"
%%%

Pick one place to apply Theorem 1.5 (a) and reduce three transpositions to one. On paper, state to which matrix Theorem 1.5 (a) is applied to give $`τ(τ(τ(m)))=τ(m)`; in Lean, prove `transpose_three`.

```
cp -n exercises/01/C01-GOAL.lean MyC01Goal.lean
python3 check_exercise.py C01-GOAL MyC01Goal.lean
```

Hint: `transpose_twice` applies to every matrix. To which matrix must you apply it to get the left-hand side of the goal?

[Solution ↓](chapter-01/index.html#sol-C01-GOAL)

## C01-COORD · Reading one coordinate ★★
%%%
tag := "C01-COORD"
%%%

Write step 2 of the proof in §1.5 in Lean. The coordinate `(i, j)` of a matrix transposed twice is the same coordinate of the original matrix. Prove the theorem `coordinate`, and explain from the definition of `transpose` why `rfl` closes it.

```
cp -n exercises/01/C01-COORD.lean MyC01Coord.lean
python3 check_exercise.py C01-COORD MyC01Coord.lean
```

Hint: in the goal, `i : Fin m.rows` and `j : Fin m.cols`. Unfolding the outer `transpose` once turns the left-hand side into `(transpose m).entry j i`. What does unfolding the inner one give?

[Solution ↓](chapter-01/index.html#sol-C01-COORD)

## C01-VALUE · Three transpositions in an expression ★★
%%%
tag := "C01-VALUE"
%%%

Apply Theorem 1.5 (b) once to obtain a statement about expressions. This is the expression version of [C01-GOAL](chapter-01/index.html#C01-GOAL). On paper, state to which expression Theorem 1.5 (b) is applied to give $`v_ρ(T(T(T(e))))=v_ρ(T(e))`; in Lean, prove `value_three`.

```
cp -n exercises/01/C01-VALUE.lean MyC01Value.lean
python3 check_exercise.py C01-VALUE MyC01Value.lean
```

Hint: for the left-hand side `value ρ (.trans (.trans e))` of `value_trans_trans` to match the left-hand side of the goal, which expression must stand in place of `e`?

[Solution ↓](chapter-01/index.html#sol-C01-VALUE)

# Homework
%%%
tag := "ch01-homework"
number := false
%%%

The homework extends the language. We add to expressions the scalar multiple $`a·e` with an integer factor. The value of $`a·e` is the matrix of the same shape with every entry multiplied by the integer $`a`. This homework starts the scalar-multiplication thread. Chapters 2 and 3 give $`a·e` an error rule and Chapter 5 adds a traversal. Chapter 6 gives it an instruction and Chapter 7 translates it. Chapter 8 adds a shape rule, Chapter 9 gives the instruction a small-step rule, and [Chapter 10](chapter-10/index.html#C10-SCALE) closes the thread with forward simulation.

The scalar multiple of a matrix is `scaleMatrix`. The homework of later chapters uses this same definition.

```lean
def scaleMatrix (a : Int) (m : Matrix) : Matrix :=
  ⟨m.rows, m.cols, fun i j => a * m.entry i j⟩
```

Each Lean file of the homework defines its own extended language `SExpr` and its value function `svalue`. So that these names do not clash with the declarations of the chapter file, each file uses its own namespace (`C01Scale` and so on). Chapter 2 defines its own `SExpr`, which also has addition. Later chapters use the second theorem of [C01-SWAP](chapter-01/index.html#C01-SWAP) under the name `transpose_scale`; it is stated after the solution of that problem.

## C01-SCALE · One equation for the value ★
%%%
tag := "C01-SCALE"
%%%

The `svalue` of the starter file adds a fourth line `.scale` to the three lines of `value`. On paper, write $`v_ρ(a·e)=…` in the style of Definition 1.4. In Lean, write the fourth line, which is left as `sorry`.

```
cp -n exercises/01/C01-SCALE.lean MyC01Scale.lean
python3 check_exercise.py C01-SCALE MyC01Scale.lean
```

Hint: the value of $`a·e` is determined by the value of its child $`e` alone. Write the line in the same form as the third line `.trans`, using `scaleMatrix`.

[Solution ↓](chapter-01/index.html#sol-C01-SCALE)

## C01-SWAP · A proof from one coordinate ★★
%%%
tag := "C01-SWAP"
%%%

Transposing a matrix multiplied by $`a` gives the same result as multiplying the transposed matrix by $`a`. On paper, take $`m` of shape $`r×c` and a coordinate $`(i,j)` ($`0≤i<c`, $`0≤j<r`), and compute the shapes of $`τ(a·m)` and $`a·τ(m)` and their entries at $`(i,j)`. In Lean, find which definitions must be unfolded for the same computation, and close the shape law `scale_shape` and `transpose_scale` with `rfl`.

```
cp -n exercises/01/C01-SWAP.lean MyC01Swap.lean
python3 check_exercise.py C01-SWAP MyC01Swap.lean
```

Hint: unfold `transpose` and `scaleMatrix` once each. Which anonymous constructor value does each side become?

[Solution ↓](chapter-01/index.html#sol-C01-SWAP)

## C01-ORDER · `T(a·e)` and `a·T(e)` ★★
%%%
tag := "C01-ORDER"
%%%

Show that the two expressions $`T(a·e)` and $`a·T(e)` have the same value in every environment. On paper, let $`m=v_ρ(e)` and use the equation $`τ(a·m)=a·τ(m)` from [C01-SWAP](chapter-01/index.html#C01-SWAP). In Lean, prove `value_trans_scale`. The theorem of C01-SWAP is available as `transpose_scale`.

```
cp -n exercises/01/C01-ORDER.lean MyC01Order.lean
python3 check_exercise.py C01-ORDER MyC01Order.lean
```

Hint: as in the proof of Theorem 1.5 (b), no case analysis on $`e` is needed. If you unfold `svalue` by one layer on each side, what equation between matrices remains?

[Solution ↓](chapter-01/index.html#sol-C01-ORDER)

## C01-HAND · A hand calculation checked in Lean ★
%%%
tag := "C01-HAND"
%%%

Compute $`2·A` on paper. Write in `hw4a` the shape and rows of the matrix obtained by doubling every entry of $`A`. Then write in `hw4b` the shape and rows of its transpose $`τ(2·A)`. The format is that of the output of `view` (see [C01-CALC](chapter-01/index.html#C01-CALC)). Lean confirms the calculations with `rfl`.

```
cp -n exercises/01/C01-HAND.lean MyC01Hand.lean
python3 check_exercise.py C01-HAND MyC01Hand.lean
```

Hint: the rows of $`A` are \[−2, −1, 0\], \[1, 2, 3\]. The transpose after doubling equals $`2·τ(A)`, and you read the rows of $`τ(A)` in §1.2.

[Solution ↓](chapter-01/index.html#sol-C01-HAND)

## C01-ZERO · `0·e` is not a constant ★
%%%
tag := "C01-ZERO"
%%%

$`0·e` is a zero matrix, but its shape follows the value of $`e`. Show that the transformation replacing $`0·x` with the zero literal `zeroLit` of shape $`1×1` cannot be applied in every environment. In the environment $`ρ_A`, first find on paper the shapes of the values of the two expressions, write them in `hw5a` and `hw5b`, and confirm them with `rfl`. `shape` returns the shape (number of rows, number of columns).

On paper, start from the fact that two values of different shapes are not the same matrix, and argue that, since $`0·x` and `zeroLit` give different results under $`ρ_A`, the transformation cannot be applied in every environment. In an environment where $`x` is a $`1×1` matrix the two results may agree. A correct transformation must give equal values in every environment, so a mismatch in one environment is enough.

```
cp -n exercises/01/C01-ZERO.lean MyC01Zero.lean
python3 check_exercise.py C01-ZERO MyC01Zero.lean
```

Hint: under $`ρ_A`, what is the value of $`x`, and what is its shape? Does the value of a literal depend on the environment?

[Solution ↓](chapter-01/index.html#sol-C01-ZERO)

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

Applying `transpose_twice` to the matrix `transpose m` gives `transpose (transpose (transpose m)) = transpose m` at once. The first two transpositions on the left are the left-hand side of `transpose_twice`, and the last one is part of the argument `transpose m`. On paper, this is Theorem 1.5 (a) applied to $`τ(m)` instead of $`m`.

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

Apply `value_trans_trans` to the expression `.trans e`. Its left-hand side is `value ρ (.trans (.trans (.trans e)))` and its right-hand side is `value ρ (.trans e)`. On paper, this is Theorem 1.5 (b) applied to $`T(e)` instead of $`e`.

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

The chapter file states the second theorem once more, outside the namespace of the problem, and later chapters use it as `Chapter01.transpose_scale`.

```lean
theorem transpose_scale (a : Int) (m : Matrix) :
    transpose (scaleMatrix a m) = scaleMatrix a (transpose m) := rfl
```

## C01-ORDER
%%%
tag := "sol-C01-ORDER"
%%%

Unfolding the definition, `svalue ρ (.trans (.scale a e))` is `transpose (scaleMatrix a (svalue ρ e))` and `svalue ρ (.scale a (.trans e))` is `scaleMatrix a (transpose (svalue ρ e))`. This is exactly the conclusion of `transpose_scale` for the matrix `svalue ρ e`. It is the same as taking $`m=v_ρ(e)` on paper and using $`τ(a·m)=a·τ(m)`. No case analysis on $`e` is needed, for the same reason as in Theorem 1.5 (b).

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
