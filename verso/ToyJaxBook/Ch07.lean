import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Ch06

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Correctness of Code Generation" =>
%%%
tag := "ch07"
file := "chapter-07"
%%%

:::chapterGuide
*In this chapter.* Define code generation `compile`, prove stack preservation for arbitrary initial stacks, and combine optimization with sequential execution to prove compiler correctness for any continuation.

*Prerequisites.* Chapter 5 optimizer soundness (`opt_equiv`) and Chapter 6 sequential execution (`run_append`).

*Next.* Try the scalar-multiple homework across the chapters, or browse the full Lean 4 modules in the source viewer and GitHub Codespaces.
:::

*Lean 4* · [ToyJaxBook.Core.Ch07](lean/Ch07.html) (compiler correctness) · [All Lean sources](lean/index.html)

In Chapter 6 we translated the folded expression $`x+⟨B⟩` by hand into the instructions $`[\mathrm{load}\ x,\ \mathrm{push}\ B,\ \mathrm{add}]` and ran them on the initial stack $`[D]`. When the three instructions finished, the stack was $`[S,D]`, and the saved $`D` had never been read. With the initial stack $`[B]` the three instructions likewise left $`[S,B]`, and only the $`\mathrm{add}` appended after them made $`B` an operand. Now suppose a caller inserts these three instructions in the middle of its own code. The caller has saved the matrix $`D` on the stack, and once it receives the value of $`E` it wants to transpose it. The instructions to run are $`[\mathrm{load}\ x,\ \mathrm{push}\ B,\ \mathrm{add},\ \mathrm{transpose}]` and the initial stack is $`[D]`. If $`x` is $`A`, does the saved $`D` stay in place to the end? If $`x` is $`D`, does the caller's $`\mathrm{transpose}` run? The calculations of Chapter 6 already supply what we need to answer both questions, but they answer them only for three instructions that a person chose by looking at one expression $`E`. The harder question comes next. If a function, rather than a person, produces the instructions from an expression, how do we prove that for every expression, whatever stack the caller has saved and whatever instructions it appends afterwards, the function keeps the value and the first error that the source promised?

If the evaluation of Chapters 1 and 2 is an idealized interpreter and the machine of Chapter 6 is an idealized processor, then the translation $`G` that this chapter defines is an idealized compiler. An interpreter takes an expression and computes its value at once. A compiler computes nothing itself; it produces instructions for the machine to run. So the claim that a compiler is right can only stand as a theorem saying “running the instructions agrees with evaluating the expression”. When you finish this chapter you should be able to state that theorem in two steps (Theorem 7.2, Theorem 7.3) and prove it case by case. You should also be able to decide, with a theorem, whether a failure of the code a caller appended is an error of the source or an error of the caller's code. Theorem 7.3 of this chapter answers the question posed at the start of the book.

```lean -show
namespace Chapter07

open Chapter01 (Matrix transpose)
open Chapter02 (Expr Env EvalError eval addMatrices competing SExpr seval)
open Chapter04 (A B D ρA ρD sumExpr bigE)
open Chapter05 (opt opt_equiv sopt)
open Chapter06 (Instr Stack VMError step run run_append Observation observeStack
  ScaleInstr stepScale runScale)
```

# What we take from earlier chapters
%%%
tag := "compiler-prerequisites"
number := false
%%%

This chapter uses almost everything the previous six chapters built. A matrix value $`m` consists of a row count, a column count and an integer at each coordinate, and the transpose $`τ(m)` swaps the two axes. The matrices in our examples are $`A` and $`D` from Chapter 1, $`B` added in Chapter 2, and the sum $`S=A+B`.

:::table +header
*
  * Name
  * Shape
  * Rows
*
  * $`A`
  * 2×3
  * \[−2, −1, 0\], \[1, 2, 3\]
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

There are two environments, the same as in Chapter 4. $`ρ_A` gives $`x` the value $`A`, $`ρ_D` gives $`x` the value $`D`, and both give $`y` the value $`D`. The running example of this book is $`E=T(T(x+⟨B⟩))`. The evaluation of Chapter 3 (Definition 3.1) takes an expression and an environment and returns $`\mathrm{ok}(m)` or $`\mathrm{error}(d)`. Addition computes the left side first; if the left side fails it does not look at the right side, and if the two values have different shapes it fails with $`\mathrm{mismatch}(p,q)`, which puts the left shape first. $`E` gives $`\mathrm{ok}(S)` in $`ρ_A` and $`\mathrm{error}(\mathrm{mismatch}(3×1,\,2×3))` in $`ρ_D`.

Chapter 5 defined the optimizer $`\mathrm{opt}` (Definition 5.1) and computed $`\mathrm{opt}(E)=x+⟨B⟩`. Theorem 5.2 says that $`\mathrm{opt}(e)≈e` for every expression $`e`, that is, $`\mathrm{eval}\ ρ\ (\mathrm{opt}(e))=\mathrm{eval}\ ρ\ e` in every environment $`ρ`. If the result is a value, it is the same value; if it is an error, it is the same error, down to the order of the two shapes.

Chapter 6 built the machine that runs these expressions. There are four instructions. $`\mathrm{load}\ x` reads the value of $`x` from the environment and pushes it on top of the stack, and $`\mathrm{push}\ m` pushes the matrix $`m`. $`\mathrm{transpose}` replaces the single value on top by its transpose, and fails with $`\mathrm{stackUnderflow}(1)` if the stack is empty. When the stack is $`b::a::s`, $`\mathrm{add}` pops the top $`b` as the right operand and the $`a` below it as the left operand, and places $`a+b` on $`s`. If the shapes differ, it fails by wrapping the same $`\mathrm{mismatch}` error $`d` that the source gives into the machine error $`\mathrm{eval}(d)`, and if there are fewer than two values it fails with $`\mathrm{stackUnderflow}(2)` (Definition 6.1). We write stacks from the top down: $`[S,D]` is the stack with $`S` on top and $`D` below it. Running an instruction sequence, $`\mathrm{run}\ ρ\ p\ s`, executes the instructions one at a time from the front, and if some instruction fails it stops right there with that error (Definition 6.2).

Theorem 6.3 of Chapter 6 is used in the proofs of Theorems 7.2 and 7.3. Running the concatenation $`p++q` of two instruction sequences is the same as running $`p` first and, if it succeeds, running $`q` on the resulting stack. The symbol $`>>=` writes this “pass the stack on if it succeeds, and return the error unchanged if it fails”. $`\mathrm{ok}(v)>>=f` is $`f(v)`, and $`\mathrm{error}(d)>>=f` is $`\mathrm{error}(d)`. Recall also one corollary from Chapter 6: if $`p` ends in an error, then $`p++q` ends in the same error and none of the instructions of $`q` runs. In Lean we take both theorems exactly as the earlier chapters declared them. The block below shows the statements of `run_append` from Chapter 6 and `opt_equiv` from Chapter 5, in that order.

```lean (name := earlierTheorems)
#check @run_append
#check @opt_equiv
```

```leanOutput earlierTheorems
run_append : ∀ (ρ : Env) (first second : List Instr) (stack : Stack),
  run ρ (first ++ second) stack = run ρ first stack >>= run ρ second
```

```leanOutput earlierTheorems
opt_equiv : ∀ (e : Expr), opt e ≈ e
```

The stacks in an execution result contain matrices that hold functions, so Lean cannot compare two results directly. We therefore compare them after turning each matrix into its shape and its list of rows. Chapter 6's `observeStack` does to execution results what Chapter 2's `observe` did to evaluation results, and this chapter uses it unchanged. The block below shows the two constructors of `Observation` and the type of `observeStack`.

```lean (name := observeStackQuote)
#check @Observation.ok
#check @Observation.error
#check @observeStack
```

```leanOutput observeStackQuote
Observation.ok : List ((Nat × Nat) × List (List Int)) → Observation
```

```leanOutput observeStackQuote
Observation.error : VMError → Observation
```

```leanOutput observeStackQuote
observeStack : Except VMError Stack → Observation
```

# The translation rules and the two codes of $`E`
%%%
tag := "translation-rules"
%%%

When you translated $`x+⟨B⟩` into instructions in Chapter 6, you followed rules of your own. To add, both operands must be on the stack, so you push the value of the left operand first, push the value of the right operand on top of it, and then run $`\mathrm{add}`. The right value then lies on top and the left value below it, which matches the order in which $`\mathrm{add}` reads its operands. Transposition works the same way: push the value of the child first, then run $`\mathrm{transpose}`. Writing these rules down for each of the four forms of an expression gives the translation function. This way of producing instructions, reading the tree of an expression from the bottom up and, at an addition, from the left branch first, follows the translation that Xavier Leroy's lectures on compiler verification (_Compiler verification_) use to turn arithmetic expressions into code for a stack machine.

Read the translation $`G(e)` as “an instruction sequence that pushes exactly one value, the value of $`e`, on top of whatever stack is there”. This sentence is not yet a definition but a property we want. The definition is the four equations below, and the fact that this definition really has the property is Theorem 7.2.

*Definition 7.1 (Code generation).* The code $`G(e)` of an expression $`e` is defined by the following four equations.

$$`\begin{gathered}G(⟨m⟩)=[\mathrm{push}\ m] \qquad G(x)=[\mathrm{load}\ x] \\ G(T(e))=G(e)++[\mathrm{transpose}] \qquad G(l+r)=G(l)++G(r)++[\mathrm{add}]\end{gathered}`

The first two equations translate a leaf into a single instruction. Read the third as “run the code of the child $`e`, then transpose the top value”. The fourth equation is the heart of the matter. Read it like this: “(1) $`G(l)` pushes the value of $`l`, and (2) on top of it $`G(r)` pushes the value of $`r`; then (3) $`\mathrm{add}` pops the value of $`r` on top as the right operand and the value of $`l` below it as the left operand, and places their sum.” In (2), $`G(r)` starts not on the empty stack but on a stack that already holds the value of $`l`. This fact becomes the question of §7.2. Also, since $`++` is associative, we wrote the right-hand side of the fourth equation without parentheses. In Lean it groups to the left, as $`(G(l)++G(r))++[\mathrm{add}]`, and this difference causes trouble once, in §7.3.

Let us apply the definition to $`E`. Writing out one equation at a time, from the outside in, gives the following.

$$`\begin{aligned}G(T(T(x+⟨B⟩)))&=G(T(x+⟨B⟩))++[\mathrm{transpose}] \\ &=G(x+⟨B⟩)++[\mathrm{transpose}]++[\mathrm{transpose}] \\ &=G(x)++G(⟨B⟩)++[\mathrm{add}]++[\mathrm{transpose}]++[\mathrm{transpose}] \\ &=[\mathrm{load}\ x,\ \mathrm{push}\ B,\ \mathrm{add},\ \mathrm{transpose},\ \mathrm{transpose}]\end{aligned}`

The code of the original $`E` has five instructions. The expression folded in Chapter 5 is $`\mathrm{opt}(E)=x+⟨B⟩`, so its code is the front part of the third line, namely the three instructions $`G(\mathrm{opt}(E))=[\mathrm{load}\ x,\ \mathrm{push}\ B,\ \mathrm{add}]`. They are the instructions you wrote by hand in Chapter 6. The code before folding and the code after folding differ only in the two trailing $`\mathrm{transpose}` instructions.

Let us follow the first question of the introduction with this code. Here $`x=A`, the initial stack is $`[D]`, and the caller has appended $`[\mathrm{transpose}]` after $`G(\mathrm{opt}(E))`. The table below records the stack after each instruction. The right column shows what happens when the five instructions from before folding are put in the same place.

:::table +header
*
  * Instruction run
  * $`G(\mathrm{opt}(E))++[\mathrm{transpose}]`
  * $`G(E)++[\mathrm{transpose}]`
*
  * (start)
  * $`[D]`
  * $`[D]`
*
  * $`\mathrm{load}\ x`
  * $`[A,D]`
  * $`[A,D]`
*
  * $`\mathrm{push}\ B`
  * $`[B,A,D]`
  * $`[B,A,D]`
*
  * $`\mathrm{add}`
  * $`[S,D]`　(end of generated code)
  * $`[S,D]`
*
  * $`\mathrm{transpose}`
  * $`[τ(S),D]`　(caller's instruction)
  * $`[τ(S),D]`
*
  * $`\mathrm{transpose}`
  * —
  * $`[S,D]`　(end of generated code)
*
  * $`\mathrm{transpose}`
  * —
  * $`[τ(S),D]`　(caller's instruction)
:::

$`\mathrm{add}` adds the top $`B` as the right operand and the $`A` below it as the left operand, placing $`A+B=S`. When the generated code ends, the stack is $`[S,D]` in both columns. A single value $`S` of the source has been pushed on the initial stack $`[D]`, and $`D` was never read. Then the caller's $`\mathrm{transpose}` turns $`S` into $`τ(S)=[[−1,2],[0,3],[1,4]]`. The final stack is $`[τ(S),D]` in both columns. The right column passes through $`[τ(S),D]` once more on the way, but the stack that the generated code hands to the caller and the final result are the same.

With $`x=D` the same code ends differently. After $`\mathrm{load}\ x` the stack is $`[D,D]`, and after $`\mathrm{push}\ B` it is $`[B,D,D]`. $`\mathrm{add}` tries to add the left $`D` (3×1) and the right $`B` (2×3) and fails with $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`. By the corollary of Chapter 6, the caller's $`\mathrm{transpose}` does not run. The wrapped error $`\mathrm{mismatch}(3×1,\,2×3)` is the same as the first error that the source $`E` gives in $`ρ_D`, down to the order of the shapes. So the answers to the two questions are these: on success the saved $`D` remains, and on failure the caller's instructions never start.

Lean's `compile` corresponds line by line to the four equations of Definition 7.1. The pattern on the left is a constructor of expressions, and the right side is the right-hand side of the equation.

```lean (name := compile)
def compile : Expr → List Instr
  | .lit m => [.push m]
  | .var x => [.load x]
  | .trans e => compile e ++ [.transpose]
  | .add l r => compile l ++ compile r ++ [.add]
```

Chapters 2 and 3 wrote evaluation in two ways, as rules (an inductive predicate) and as a function, because rules reveal even which premises they require and which they do not. For translation a single function is enough. An expression has exactly one code, and translation itself never fails. What can fail is _running_ the code, and Chapter 6's $`\mathrm{run}` has already fixed what that means. Everything this chapter proves is an equation about “what comes out when $`G(e)` runs”. That is also why the translation is defined to join pieces of code with $`++`. At each such seam, the proof cuts the run with Theorem 6.3.

Let us check the hand calculation above in Lean. Both codes follow by unfolding the definition, so they are `rfl`. We pin the results of running with `#guard`. The first line is the stack $`[S,D]` at the moment the generated code ends, and the second is $`[τ(S),D]` after the caller's transpose has run too.

```lean (name := two_codes)
example : compile bigE =
    [.load "x", .push B, .add, .transpose, .transpose] := rfl

example : compile (opt bigE) = [.load "x", .push B, .add] := rfl
```

```lean (name := handRun)
#guard observeStack (run ρA (compile (opt bigE)) [D]) ==
  .ok [((2, 3), [[-1, 0, 1], [2, 3, 4]]), ((3, 1), [[2], [1], [0]])]

#guard observeStack (run ρA (compile (opt bigE) ++ [.transpose]) [D]) ==
  .ok [((3, 2), [[-1, 2], [0, 3], [1, 4]]), ((3, 1), [[2], [1], [0]])]
```

# Why a theorem about the empty stack is not enough
%%%
tag := "empty-stack"
%%%

Chapter 6 showed by calculation that the three instructions a person chose leave the initial stack alone and push just one value on it, both on $`[D]` and on $`[B]`. This chapter wants to prove the same property for the generated code of _every_ expression. How, then, should the theorem treat the initial stack? If we first try the simplest statement, the one that starts on the empty stack, we see exactly what is missing. The first statement that comes to mind is this: “if $`\mathrm{eval}\ ρ\ e=\mathrm{ok}(m)` then $`\mathrm{run}\ ρ\ (G(e))\ []=\mathrm{ok}([m])`, and if $`\mathrm{eval}\ ρ\ e=\mathrm{error}(d)` then the run gives $`\mathrm{error}(\mathrm{eval}(d))`.” This statement is true. But it cannot be proved by induction on expressions. Let us see why on an expression whose right operand is itself an addition.

```lean (name := nested)
def nested : Expr := .add (.lit B) (.add (.var "x") (.lit B))

example : compile nested = [.push B, .load "x", .push B, .add, .add] := rfl
```

The code of $`\mathrm{nested}=⟨B⟩+(x+⟨B⟩)` is $`G(⟨B⟩)=[\mathrm{push}\ B]`, followed by the code of the right expression, $`[\mathrm{load}\ x,\ \mathrm{push}\ B,\ \mathrm{add}]`, and finally the outer $`\mathrm{add}`. Running it in $`ρ_A` on the empty stack, the stack passes through $`[B]`, $`[A,B]`, $`[B,A,B]` and $`[S,B]`, and the last $`\mathrm{add}` places $`B+S`, leaving the single matrix $`[[0,1,2],[3,4,5]]`. At the moment the code of the right expression starts, the stack is not $`[]` but $`[B]`. What the three instructions of the right expression do is push $`S` on top of this $`B`.

If we try to prove the empty-stack statement by induction on $`e`, we get stuck in the addition case. The induction hypothesis, for the children too, speaks only about the empty stack. For the right child $`r` it gives “running $`G(r)` on $`[]` yields $`[b]`”. But what we need is “running $`G(r)` on $`[a]` yields $`[b,a]`”. The child's code runs on a stack that the induction hypothesis says nothing about. The transpose case has no such problem, because in $`G(T(c))` the child's code $`G(c)` starts on the same stack as its parent. The problem arises only in the right branch of an addition.

The remedy is to make the statement stronger. Instead of fixing the initial stack to $`[]`, we let it be an arbitrary $`s`. Then the induction hypothesis also speaks about an arbitrary stack, so in the right branch we can use it with $`a::s` in place of $`s`. The statement to prove became stronger, and yet the proof became possible. This is the same phenomenon as the strengthening of the induction hypothesis that Section 6.7 of _The Hitchhiker’s Guide to Logical Verification_ (from now on, the _Hitchhiker’s Guide_) shows with the evenness predicate, and it is the same reason that Chapter 6 generalized the initial stack with `generalizing` when it proved Theorem 6.3. The empty-stack statement becomes a corollary of the strong statement with $`s=[]`.

The caller's side needs the same generalization. The caller in the introduction saved $`D` on the stack and appended $`\mathrm{transpose}` after the code. The empty-stack statement says nothing about this call. We must handle both the caller's initial stack $`s` and the code $`k` that the caller appends. This chapter handles them in turn. First, Theorem 7.2 states the result of running only the generated code, without $`k`, on an arbitrary $`s`. Then Theorem 7.3 appends $`k` and inserts the optimizer as well. Theorem 6.3 takes care of $`k` in one step, so no new induction is needed.

# Generated code and the initial stack
%%%
tag := "compile-stack"
%%%

Let us first state the conclusion of the theorem in words. If the source succeeds with $`m`, the generated code pushes the single value $`m` on the initial stack $`s` and leaves $`s` untouched. If the source fails with the first error $`d`, the generated code fails by wrapping that error into the machine error $`\mathrm{eval}(d)`. Theorem 7.2 writes this sentence directly as an equation. Its right-hand side splits into two cases according to the result of evaluating the source.

*Theorem 7.2 (Generated code and the initial stack).* For every environment $`ρ`, expression $`e` and stack $`s`, if $`\mathrm{eval}\ ρ\ e=\mathrm{ok}(m)` then $`\mathrm{run}\ ρ\ (G(e))\ s=\mathrm{ok}(m::s)`, and if $`\mathrm{eval}\ ρ\ e=\mathrm{error}(d)` then $`\mathrm{run}\ ρ\ (G(e))\ s=\mathrm{error}(\mathrm{eval}(d))`.

_Proof._ By structural induction on $`e`. We take the induction hypothesis to be a statement that holds for *every* stack. That is, the induction hypothesis for a child $`c` says “for every $`s'`, running $`G(c)` on $`s'` gives the result above”.

_Case $`⟨m⟩`._ $`G(⟨m⟩)=[\mathrm{push}\ m]`. One step gives $`\mathrm{ok}(m::s)`, and $`\mathrm{eval}\ ρ\ ⟨m⟩=\mathrm{ok}(m)`. The two sides agree.

_Case $`x`._ Running $`G(x)=[\mathrm{load}\ x]` gives $`\mathrm{ok}(ρ(x)::s)`, and $`\mathrm{eval}\ ρ\ x=\mathrm{ok}(ρ(x))`.

_Case $`T(c)`._ $`G(T(c))=G(c)++[\mathrm{transpose}]`. Cutting the run at the seam with Theorem 6.3 gives $`\mathrm{run}\ ρ\ (G(c))\ s>>=\mathrm{run}\ ρ\ [\mathrm{transpose}]`. We use the induction hypothesis at $`s` on the front part and split on the result of $`c`. If $`c` fails with $`\mathrm{error}(d)`, the front part is $`\mathrm{error}(\mathrm{eval}(d))`, and $`>>=` returns this error unchanged. $`T(c)` also fails with the same $`d`, so the two sides agree. If $`c` succeeds with $`m`, the front part is $`\mathrm{ok}(m::s)`, and then $`\mathrm{transpose}` replaces the top, giving $`\mathrm{ok}(τ(m)::s)`. The value of $`T(c)` is $`τ(m)`, so the two sides agree.

_Case $`l+r`._ Group the code as $`G(l+r)=G(l)++(G(r)++[\mathrm{add}])` (associativity of $`++`). Cut between $`G(l)` and the rest with Theorem 6.3, and use the induction hypothesis at $`s` on the front part.

* _If $`l` fails with $`\mathrm{error}(d)`,_ the front part is $`\mathrm{error}(\mathrm{eval}(d))` and the rest does not run. The source also fails with $`d` without looking at the right side (the left-failure rule of Chapter 3).
* _If $`l` succeeds with $`a`,_ the front part is $`\mathrm{ok}(a::s)`, and what remains is to run $`G(r)++[\mathrm{add}]` on the stack $`a::s`. Cut again with Theorem 6.3 and use the induction hypothesis on $`G(r)`. This time the stack at which we use the induction hypothesis is not $`s` but $`a::s`. Here we rely on having stated the induction hypothesis for every stack at the start of the proof.
  * _If $`r` fails with $`\mathrm{error}(d)`,_ $`\mathrm{add}` does not run and the result is $`\mathrm{error}(\mathrm{eval}(d))`. The source also fails with $`d`, by the rule in which the left side succeeds and the right side fails.
  * _If $`r` succeeds with $`b`,_ the stack is $`b::a::s` and the only instruction left is $`\mathrm{add}`. $`\mathrm{add}` reads the top $`b` as the right operand and the $`a` below it as the left operand, and computes $`a+b`. If the shapes agree, it places the sum $`m` on $`s`, giving $`\mathrm{ok}(m::s)`; otherwise the result is $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(\mathrm{shape}\ a,\ \mathrm{shape}\ b)))`. The addition of the source adds the same $`a` and $`b` in the same order, so the two results agree. □

Note that in the last case of addition two orders matched. The first is which child is computed first: the source evaluates from the left, and the code runs $`G(l)` first. The second is which of the two values is read as the left operand: the source puts the value of $`l` on the left, and $`\mathrm{add}` reads the lower value on the stack, that is, the $`a` pushed first, as the left operand. If either of them goes wrong, the difference may not show on inputs that succeed, but the content of the error changes. §7.5 gives an example.

The table below collects where the induction hypothesis and Theorem 6.3 were used.

:::table +header
*
  * Case
  * Seam cut with Theorem 6.3
  * Stack at which the induction hypothesis is used
*
  * $`⟨m⟩`, $`x`
  * None (one instruction)
  * None
*
  * $`T(c)`
  * $`G(c)` ∣ $`[\mathrm{transpose}]`
  * $`s` for $`c`
*
  * $`l+r`
  * $`G(l)` ∣ $`G(r)++[\mathrm{add}]`, then $`G(r)` ∣ $`[\mathrm{add}]`
  * $`s` for $`l`, $`a::s` for $`r`
:::

Let us check the addition case on $`\mathrm{nested}` from §7.2. In $`ρ_A` with the initial stack $`[]`, the code of the left $`⟨B⟩` leaves $`[B]`. The code of the right $`x+⟨B⟩` starts on $`a::s=[B]`, and Theorem 7.2 for the right expression (whose value is $`S`) gives $`[S,B]`. The last $`\mathrm{add}` places $`B+S`. In $`ρ_D` the right expression fails with $`\mathrm{mismatch}(3×1,\,2×3)`, so the right code fails with the same error on top of $`[B]`, and the outer $`\mathrm{add}` does not run. The source $`\mathrm{nested}` gives the same first error in $`ρ_D`.

One fact follows at once from Theorem 7.2: neither case of the right-hand side contains $`\mathrm{stackUnderflow}`.

*Corollary (Generated code never underflows the stack).* For every $`ρ`, $`e`, $`s` and $`n`, $`\mathrm{run}\ ρ\ (G(e))\ s≠\mathrm{error}(\mathrm{stackUnderflow}(n))`.

_Proof._ By Theorem 7.2 the result is either $`\mathrm{ok}(m::s)` or $`\mathrm{error}(\mathrm{eval}(d))`. The first is not an error, and the second is an error built with a different constructor. □

This corollary holds even if the initial stack is empty and even if the shapes of the inputs do not fit. The reason is that an $`\mathrm{add}` inside generated code always runs on the two values that $`G(l)` and $`G(r)` pushed, one each, and a $`\mathrm{transpose}` runs on the value that $`G(c)` pushed. Generated code provides for itself the values it uses. So if a stack underflow occurred anywhere in a run, its cause lies outside the generated code, that is, in the caller's code. §7.6 uses this fact.

The Lean proof splits into the same cases in the same order. The right-hand side of the statement contains a `match`. It writes, inside the statement itself, that the conclusion depends on the result of evaluating the source. When the proof uses `cases eval ρ c`, every `eval ρ c` in the goal becomes a single constructor, and the `match` computes to one branch. This is what `cases eval ρ d with` did in Chapter 4.

```lean (name := compile_stack)
theorem compile_stack (ρ : Env) (e : Expr) (s : Stack) :
    run ρ (compile e) s =
      match eval ρ e with
      | .ok m => .ok (m :: s)
      | .error d => .error (.eval d) := by
  induction e generalizing s with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    rw [compile, run_append, ih]
    simp only [eval]
    cases eval ρ c <;> rfl
  | add l r ihL ihR =>
    rw [compile, List.append_assoc, run_append, ihL]
    simp only [eval]
    cases eval ρ l with
    | error d => rfl
    | ok a =>
      change run ρ (compile r ++ [.add]) (a :: s) = _
      rw [run_append, ihR]
      cases eval ρ r with
      | error d => rfl
      | ok b =>
        change run ρ [.add] (b :: a :: s) =
          match addMatrices a b with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d)
        simp only [run, step]
        cases addMatrices a b <;> rfl
```

The table below matches each step of the prose proof to the Lean code.

:::table +header
*
  * Prose proof
  * Lean code
*
  * Induction on $`e`, with the induction hypothesis for every stack
  * `induction e generalizing s with`
*
  * Leaves: run a single instruction
  * `| lit m => rfl`, `| var x => rfl`
*
  * $`T(c)`: cut with Theorem 6.3, induction hypothesis at $`s`
  * `rw [compile, run_append, ih]`
*
  * $`T(c)`: two cases on the result of $`c`
  * `simp only [eval]`, `cases eval ρ c <;> rfl`
*
  * $`l+r`: associativity, Theorem 6.3, left induction hypothesis at $`s`
  * `rw [compile, List.append_assoc, run_append, ihL]`
*
  * Split on the result of $`l`
  * `cases eval ρ l with`
*
  * Theorem 6.3 and the right induction hypothesis at $`a::s`
  * `change run ρ (compile r ++ [.add]) (a :: s) = _`, `rw [run_append, ihR]`
*
  * Split on the result of $`r`
  * `cases eval ρ r with`
*
  * One step of $`\mathrm{add}` on $`b::a::s`, then split on the result of $`a+b`
  * `change run ρ [.add] (b :: a :: s) = …`, `simp only [run, step]`, `cases addMatrices a b <;> rfl`
:::

There is one combinator we have not seen before. `t₁ <;> t₂` means “run `t₁`, then run `t₂` on every goal it leaves”. `cases eval ρ c` leaves two goals, success and failure, and in both the two sides become equal once the definitions compute, so a single `rfl` closes them. We use the combinator to avoid writing the same `rfl` twice. When the proofs of the two branches differ, we write each branch separately with `cases … with`. The addition branch is like that.

The two `change` steps in the addition branch correspond to the prose “what remains is to run … on the stack $`a::s`”. After the preceding lines, the left side of the goal has the form `Except.ok (a :: s) >>= run ρ (compile r ++ [.add])`, which is equal by definition to `run ρ (compile r ++ [.add]) (a :: s)`. Only after `change` writes it in that form does the next `rw [run_append]` find the seam. The last `change` also writes the source-side computation left on the right-hand side as a `match` on `addMatrices a b`, so that both sides can be split on the result of the same expression.

The Lean proof of the corollary has two lines. Theorem 7.2 turns the run into a `match`; then, in the two branches obtained by splitting on the result of the source, `cases h` confirms that the hypothesis `h` is an equation between different constructors. Here too `<;>` applies three tactics to the two branches in turn.

```lean (name := compile_no_underflow)
theorem compile_no_underflow (ρ : Env) (e : Expr) (s : Stack) (n : Nat) :
    run ρ (compile e) s ≠ .error (.stackUnderflow n) := by
  rw [compile_stack]
  cases eval ρ e <;> intro h <;> cases h
```

There are two places in this proof where it is easy to get stuck. The first is the generalization we saw in §7.2. If we do induction without `generalizing s`, the right induction hypothesis `ihR` speaks only about the stack `s` we received at the start. But the right code runs on `a :: s`. The fragment below isolates that situation. The goal contains `run ρ (compile r) (a :: s)` while the left side of `ihR` is `run ρ (compile r) s`, so `rw [ihR]` cannot find the pattern. `fail_if_success` pins this failure down. The only thing that can close this goal is Theorem 7.2 itself, stated for an arbitrary stack. The `set_option` on the first line turns off the unused-variable warning that arises because the hypothesis is used only inside `fail_if_success`. The same holds for the next fragment.

```lean (name := pitfall_generalize)
set_option linter.unusedVariables false in
example (ρ : Env) (r : Expr) (s : Stack) (a : Matrix)
    (ihR : run ρ (compile r) s =
      match eval ρ r with
      | .ok m => .ok (m :: s)
      | .error d => .error (.eval d)) :
    run ρ (compile r) (a :: s) =
      match eval ρ r with
      | .ok m => .ok (m :: a :: s)
      | .error d => .error (.eval d) := by
  fail_if_success rw [ihR]
  exact compile_stack ρ r (a :: s)
```

The second is the position of the seam. Lean's `++` groups to the left, so `compile (.add l r)` is `(compile l ++ compile r) ++ [.add]`. Using `rw [run_append]` on it directly cuts the run between `compile l ++ compile r` and `[.add]`. Then `run ρ (compile l) …` does not appear in the goal, and we cannot use the left induction hypothesis. The fragment below shows that failure. The proof of Theorem 7.2 first moves the parentheses with `List.append_assoc` to `compile l ++ (compile r ++ [.add])`, so that the first seam comes right after the left code. This line is the “group the code” step of the prose proof.

```lean (name := pitfall_assoc)
set_option linter.unusedVariables false in
example (ρ : Env) (l r : Expr) (s : Stack)
    (ihL : ∀ s', run ρ (compile l) s' =
      match eval ρ l with
      | .ok m => .ok (m :: s')
      | .error d => .error (.eval d)) :
    run ρ (compile (.add l r)) s =
      match eval ρ (.add l r) with
      | .ok m => .ok (m :: s)
      | .error d => .error (.eval d) := by
  rw [compile, run_append]
  fail_if_success rw [ihL]
  rw [← run_append]
  exact compile_stack ρ (.add l r) s
```

# Optimization and continuation code
%%%
tag := "optimized-continuation"
%%%

Now let us return to the caller of the introduction. The caller receives the code $`G(\mathrm{opt}(e))` of an expression that has gone through the optimizer of Chapter 5, runs it on its own stack $`s`, and follows it with its own code $`k`. What the caller wants to know is on which stack $`k` starts, or whether $`k` starts at all. The answer must be given by looking only at the source $`e`, the expression _before_ optimization, because $`e` is what the programmer wrote.

*Theorem 7.3 (Optimized code and continuation).* For every environment $`ρ`, expression $`e`, stack $`s` and instruction sequence $`k`, if $`\mathrm{eval}\ ρ\ e=\mathrm{ok}(m)` then $`\mathrm{run}\ ρ\ (G(\mathrm{opt}(e))++k)\ s=\mathrm{run}\ ρ\ k\ (m::s)`, and if $`\mathrm{eval}\ ρ\ e=\mathrm{error}(d)` then $`\mathrm{run}\ ρ\ (G(\mathrm{opt}(e))++k)\ s=\mathrm{error}(\mathrm{eval}(d))`.

Read it as “if the source succeeds with $`m`, then $`k` starts on the stack $`m::s` with $`m` pushed; if the source fails, $`k` does not start and the first error of the source is the result”. In the first case $`k` decides the final result, which means that $`k` may fail. The theorem does not compute the result of $`k` for us. It only states exactly what input $`k` receives.

_Proof._ A chain of equations that uses three theorems in turn. There is no new induction.

$$`\begin{aligned}&\mathrm{run}\ ρ\ (G(\mathrm{opt}(e))++k)\ s && \\ &=\mathrm{run}\ ρ\ (G(\mathrm{opt}(e)))\ s>>=\mathrm{run}\ ρ\ k && (4.3) \\ &=R_{\mathrm{opt}(e)}>>=\mathrm{run}\ ρ\ k && (5.2) \\ &=R_{e}>>=\mathrm{run}\ ρ\ k && (3.6)\end{aligned}`

The number in parentheses at the right of each line is the number of the theorem that the line uses. Here $`R_u` is the right-hand side of Theorem 7.2, namely the value that is $`\mathrm{ok}(m::s)` if $`\mathrm{eval}\ ρ\ u` is $`\mathrm{ok}(m)`, and $`\mathrm{error}(\mathrm{eval}(d))` if it is $`\mathrm{error}(d)`. The first line cuts between the generated code and the continuation code at the seam. The second line uses Theorem 7.2 not on the original expression but on the optimized expression $`\mathrm{opt}(e)`. This is allowed because Theorem 7.2 holds for every expression. The third line replaces $`R_{\mathrm{opt}(e)}` by $`R_e` using $`\mathrm{eval}\ ρ\ (\mathrm{opt}(e))=\mathrm{eval}\ ρ\ e`, which Theorem 5.2 provides. Finally we compute $`>>=`. If the source succeeds with $`m`, then $`\mathrm{ok}(m::s)>>=\mathrm{run}\ ρ\ k=\mathrm{run}\ ρ\ k\ (m::s)`; if it fails with $`d`, then $`\mathrm{error}(\mathrm{eval}(d))` remains unchanged. □

Each of the three lines cites one result. Theorem 6.3 of Chapter 6 lets us cut code, Theorem 7.2 of this chapter turns running generated code into evaluating the source, and Theorem 5.2 of Chapter 5 guarantees that optimization does not change that evaluation. Theorem 5.2 appears only in the third line. Removing that line leaves the same theorem for the unoptimized code $`G(e)++k`. This theorem, proved with Theorems 6.3 and 7.2 alone, is what you use directly in the exercise [C07-PLAIN](chapter-07/index.html#C07-PLAIN).

In Lean, `calc` carries the chain on paper over as it is. The first line of a `calc` writes the starting expression and the first equation, and each following line has the form `_ = e := h`, where `e` is the next expression and `h` is its justification. The underscore `_` stands for the right-hand expression of the line just above. The justification on each line corresponds to the theorem number in parentheses on paper.

```lean (name := optimized_after)
theorem optimized_after (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile (opt e) ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error d => .error (.eval d) := by
  calc run ρ (compile (opt e) ++ k) s
      = (run ρ (compile (opt e)) s >>= run ρ k) := run_append ρ _ k s
    _ = ((match eval ρ (opt e) with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d)) >>= run ρ k) := by rw [compile_stack]
    _ = (match eval ρ e with
          | .ok m => run ρ k (m :: s)
          | .error d => .error (.eval d)) := by
        rw [opt_equiv e ρ]
        cases eval ρ e <;> rfl
```

:::disclosure
Lean 4 formalization · `Chapter07.optimized_after`

The companion module `ToyJaxBook.Core.Ch07` proves compiler correctness with optimization and arbitrary continuations in `optimized_after`. [View full proof](lean/Ch07.html#optimized_after).
:::

The justification of the first line is the term `run_append ρ _ k s`, which applies Theorem 6.3 directly. In the second line, once `rw [compile_stack]` turns the run on the left into the `match` of Theorem 7.2, the two sides are equal and the line is done. The third line uses `opt_equiv e ρ`, that is, the equation `eval ρ (opt e) = eval ρ e` obtained by applying Theorem 5.2 to the environment `ρ`, to change what the `match` inspects, and closes with `rfl` the two branches obtained by splitting on the result of the source. Since $`≈` of Definition 4.1 begins with “for every $`ρ`”, passing the environment `ρ` to `opt_equiv e` gives the equation for that environment.

The second line hides a trap that comes from the way Lean handles a `match` inside a statement. Each time Lean meets a `match`, it creates an auxiliary function that computes it. This line is finished by `rw` alone because Theorem 7.2, in the same file, has already created a `match` of the same shape, and Lean reuses that auxiliary function. If you write the same `calc` in a different file, the two `match` expressions become different auxiliary functions (for example, `compile_stack.match_1` and the new theorem's `match_1`). Then the weak `rfl` that `rw` tries at the end fails to close the goal, even though the two sides look exactly the same on screen. In that case, use `rfl` once more, because the two auxiliary functions unfold to the same definition. [The solution of C07-PLAIN](chapter-07/index.html#sol-C07-PLAIN) is an example.

Including the call at the start of the chapter, let us call the same generated code in three ways. Theorem 7.3 tells us what the continuation code receives in each call.

:::table +header
*
  * $`x`
  * Initial stack $`s`
  * Continuation code $`k`
  * What Theorem 7.3 says
  * Final result
*
  * $`A`
  * $`[D]`
  * $`[\mathrm{transpose}]`
  * Run $`k` on $`[S,D]`
  * $`\mathrm{ok}([τ(S),D])`
*
  * $`A`
  * $`[]`
  * $`[\mathrm{add}]`
  * Run $`k` on $`[S]`
  * $`\mathrm{error}(\mathrm{stackUnderflow}(2))`
*
  * $`D`
  * $`[]`
  * $`[\mathrm{add}]`
  * Source error; $`k` does not run
  * $`\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`
:::

The first call is the one we ran by hand in §7.1. In the second call the whole run fails even though the source succeeds. When the generated code ends, the stack holds only $`S`, and the continuation $`\mathrm{add}` fails trying to pop two values. This failure is not the fault of the source or of the translation but of the caller, who prepared only one operand. The third call has the same continuation code but a different error. The source fails first, so the continuation $`\mathrm{add}` never starts. The three `#guard` lines below pin the last column of the table.

```lean (name := three_calls)
#guard observeStack (run ρA (compile (opt bigE) ++ [.transpose]) [D]) ==
  .ok [((3, 2), [[-1, 2], [0, 3], [1, 4]]), ((3, 1), [[2], [1], [0]])]
#guard observeStack (run ρA (compile (opt bigE) ++ [.add]) []) ==
  .error (.stackUnderflow 2)
#guard observeStack (run ρD (compile (opt bigE) ++ [.add]) []) ==
  .error (.eval (.shapeMismatch (3, 1) (2, 3)))
```

The same conclusion can also be reached by a different road: prove directly, by induction on expressions, a single statement that generalizes the initial stack $`s` and the continuation code $`k` _together_. That statement is Theorem 7.3 without $`\mathrm{opt}`. Its statement and proof are in the fold below.

:::disclosure
The direct induction: the Lean proof of `compile_correct_direct`

```lean
theorem compile_correct_direct (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile e ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error d => .error (.eval d) := by
  induction e generalizing s k with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    simp only [compile, List.append_assoc, List.cons_append, List.nil_append, ih, eval]
    cases eval ρ c <;> rfl
  | add l r ihL ihR =>
    simp only [compile, List.append_assoc, List.cons_append, List.nil_append, ihL, eval]
    cases eval ρ l with
    | error d => rfl
    | ok a =>
      change run ρ (compile r ++ .add :: k) (a :: s) = _
      rw [ihR]
      cases eval ρ r with
      | error d => rfl
      | ok b =>
        change (do
          let next ← step ρ .add (b :: a :: s)
          run ρ k next) =
            match addMatrices a b with
            | .ok m => run ρ k (m :: s)
            | .error d => .error (.eval d)
        simp only [step]
        cases addMatrices a b <;> rfl
```
:::

Both proofs are valid. There is a reason this chapter splits the work in two. The addition branch of the direct induction must handle a goal in which the continuation code is unfolded to `.add :: k`, so what the generated code does and what the caller's code does are mixed in one goal. In the split proof, Theorem 7.2 handles only the generated code, so its statement is short, and it yields properties of the generated code itself at once, like the corollary above. Theorem 6.3 takes care of appending the caller's code, and Theorem 5.2 takes care of inserting the optimizer. Theorem 7.3 only joins these three results, so it needs no induction. When the same theorem is rebuilt for a different code generator, only Theorem 7.2 changes.

# Why translation must start from the left
%%%
tag := "left-first-translation"
%%%

Consider the mistake of swapping the order of the two children's code in the addition equation of Definition 7.1. That is the translation with $`G'(l+r)=G'(r)++G'(l)++[\mathrm{add}]`. The other three equations stay as they are. Section 9.4 of the _Hitchhiker’s Guide_ shows how the semantics changes when one variable is written wrongly in the substitution rule. Here let us see which theorem is violated by the mistake of swapping the order in one equation. In Lean this translation is `rightFirst`.

```lean (name := rightFirst)
def rightFirst : Expr → List Instr
  | .lit m => [.push m]
  | .var x => [.load x]
  | .trans e => rightFirst e ++ [.transpose]
  | .add l r => rightFirst r ++ rightFirst l ++ [.add]
```

First let us see that this translation does not reveal its defect on inputs that succeed. Since $`G'(x+⟨B⟩)=[\mathrm{push}\ B,\ \mathrm{load}\ x,\ \mathrm{add}]`, in $`ρ_A` the $`\mathrm{add}` reads the $`B` pushed first as the left operand and the $`A` above it as the right operand, and computes $`B+A`. Integer addition is commutative, so $`B+A=A+B=S`. This holds in general. If two matrices have the same shape, $`b+a` and $`a+b` have the same integer at every coordinate, and the condition that the shapes agree is symmetric too. So on every input where the source succeeds, the code of `rightFirst` leaves the same stack as the code of `compile`. The two theorems in the fold below prove this.

:::disclosure
`rightFirst` on inputs that succeed: the Lean proofs of `addMatrices_swap` and `rightFirst_ok`

```lean
theorem addMatrices_swap {a b m : Matrix} (h : addMatrices a b = .ok m) :
    addMatrices b a = .ok m := by
  obtain ⟨ra, ca, fa⟩ := a
  obtain ⟨rb, cb, fb⟩ := b
  unfold addMatrices at h ⊢
  by_cases hr : ra = rb
  · subst hr
    by_cases hc : ca = cb
    · subst hc
      simp only [↓reduceDIte] at h ⊢
      rw [← h]
      congr 2
      funext i j
      exact Int.add_comm _ _
    · simp [hc] at h
  · simp [hr] at h
```

```lean
theorem rightFirst_ok (ρ : Env) (e : Expr) (m : Matrix) (s : Stack)
    (h : eval ρ e = .ok m) : run ρ (rightFirst e) s = .ok (m :: s) := by
  induction e generalizing m s with
  | lit m' => cases h; rfl
  | var x => cases h; rfl
  | trans c ih =>
    cases hc : eval ρ c with
    | error d =>
      rw [show eval ρ (.trans c) = (eval ρ c).map transpose from rfl, hc] at h
      cases h
    | ok n =>
      rw [show eval ρ (.trans c) = (eval ρ c).map transpose from rfl, hc] at h
      cases h
      rw [rightFirst, run_append, ih n s hc]
      rfl
  | add l r ihL ihR =>
    cases hl : eval ρ l with
    | error d =>
      simp only [eval, hl] at h
      cases h
    | ok a =>
      cases hr : eval ρ r with
      | error d =>
        simp only [eval, hl, hr] at h
        cases h
      | ok b =>
        simp only [eval, hl, hr] at h
        change addMatrices a b = .ok m at h
        rw [rightFirst, List.append_assoc, run_append, ihR b s hr]
        change run ρ (rightFirst l ++ [.add]) (b :: s) = _
        rw [run_append, ihL a (b :: s) hl]
        change run ρ [.add] (a :: b :: s) = _
        simp only [run, step, addMatrices_swap h]
        rfl
```
:::

So testing only with examples that succeed does not reveal this defect. The defect shows on inputs that fail. Let us look at the expression $`\mathrm{competing}=(x+y)+(T(x)+y)` of [§2.6](chapter-02/index.html#right-first-evaluation) in $`ρ_A` ($`x=A`, $`y=D`). Both children of this expression fail. We use the definition from Chapter 2 unchanged. The first block below checks with `rfl` that unfolding that definition gives the expression above.

```lean
example : competing =
    .add (.add (.var "x") (.var "y")) (.add (.trans (.var "x")) (.var "y")) := rfl
```

```lean (name := competing)
example : rightFirst competing =
    [.load "y", .load "x", .transpose, .add, .load "y", .load "x", .add, .add] := rfl

#guard observeStack (run ρA (compile competing ++ [.add]) []) ==
  .error (.eval (.shapeMismatch (2, 3) (3, 1)))
#guard observeStack (run ρA (rightFirst competing ++ [.add]) []) ==
  .error (.eval (.shapeMismatch (3, 1) (3, 2)))
```

The source evaluates the left sum $`x+y` first, and since $`A` (2×3) and $`D` (3×1) have different shapes, it fails with $`\mathrm{mismatch}(2×3,\,3×1)`. It does not evaluate the right sum. The code of `compile` also builds $`[D,A]` with $`\mathrm{load}\ x` and $`\mathrm{load}\ y` and fails with the same error at the first $`\mathrm{add}`. This is exactly what Theorem 7.2 says.

The code of `rightFirst` runs the right sum first, and within it the right operand $`y` first. $`\mathrm{load}\ y` gives $`[D]`, $`\mathrm{load}\ x` gives $`[A,D]`, and $`\mathrm{transpose}` gives $`[τ(A),D]`. Here $`τ(A)=[[−2,1],[−1,2],[0,3]]` is 3×2. The following $`\mathrm{add}` reads the top $`τ(A)` as the right operand and the $`D` below it as the left operand, so it fails with $`\mathrm{mismatch}(3×1,\,3×2)`. This differs from the error that the source promised. It differs both in which sum the error comes from and in the order in which the two shapes of that sum are written. This expression has three additions: one in each of the two children $`x+y` and $`T(x)+y`, and one at the root. In $`ρ_A` both children fail, so the addition at the root runs in none of the computations. So the errors that can be reported are the combinations of which child is computed first and fails (two ways) and in which order the two shapes of that sum are written (two ways), four in all. The table below collects them.

:::table +header
*
  * Failing sum
  * Left operand's shape first (the source's order)
  * Right operand's shape first
*
  * Left sum $`x+y`
  * $`\mathrm{mismatch}(2×3,\,3×1)`　← source, `compile`
  * $`\mathrm{mismatch}(3×1,\,2×3)`
*
  * Right sum $`T(x)+y`
  * $`\mathrm{mismatch}(3×2,\,3×1)`
  * $`\mathrm{mismatch}(3×1,\,3×2)`　← `rightFirst`
:::

The two axes of the table are the two orders noted in §7.3. The rows differ in which child is computed first, that is, in which sum yields the first error. The columns differ in which of the two values has its shape written first by the addition. Placing `evalRight`, the right-first evaluation of Chapter 2, beside them shows that the two axes move independently. Let us follow what the three computations do, and in what order, on the same input $`ρ_A` and the same expression $`\mathrm{competing}`.

_Source evaluation and `compile`._ They compute the left sum $`x+y` of the root first. They obtain the value $`A` of $`x` and the value $`D` of $`y` in turn, and since the two shapes differ they stop with $`\mathrm{mismatch}(2×3,\,3×1)`, which writes the shape of the left operand $`A` first. They do not compute the right sum. This is the top-left cell of the table.

_Chapter 2's `evalRight`._ This evaluation changes only the order, so that every addition evaluates its right operand first. At the root it enters the right sum $`T(x)+y` first, and within it obtains the value $`D` of the right $`y` first, then the value $`τ(A)` of $`T(x)`. The two shapes differ, so it fails, but the error writes the left operand $`τ(A)` first, as the source does. The result is $`\mathrm{mismatch}(3×2,\,3×1)`, and the left sum of the root is not computed. This is the bottom-left cell, where only the row has changed.

_`rightFirst`._ The order in which the code computes values is the same as for `evalRight`. $`\mathrm{load}\ y` gives $`[D]`, $`\mathrm{load}\ x` gives $`[A,D]`, and $`\mathrm{transpose}` gives $`[τ(A),D]`, so the two values that `evalRight` obtained lie on the stack in the same order. The difference lies in the next single step, $`\mathrm{add}`. $`\mathrm{add}` reads the lower $`D` as the left operand and the top $`τ(A)` as the right operand. Because the value computed first lies underneath, the source's left operand $`τ(A)` has moved to the right position. The result is $`\mathrm{mismatch}(3×1,\,3×2)`, the bottom-right cell.

In short, `evalRight` is a variant that changes only the evaluation order, and `rightFirst` is a variant that on top of that also changes the order in which operands are read. The two defects are independent. In $`x+⟨B⟩`, which has a single addition, only the second defect shows. In $`ρ_D` the source and `compile` give $`\mathrm{mismatch}(3×1,\,2×3)`, while `rightFirst` gives $`\mathrm{mismatch}(2×3,\,3×1)`. Both leaves succeed, so whichever child is computed first, the first error arises at the same addition ([C07-ORDER](chapter-07/index.html#C07-ORDER)). Conversely, had this book chosen `evalRight` as the source semantics, `rightFirst`, which only swaps the order of the two children's code, could not keep that semantics either. If the right code runs first, the right value lies underneath, and $`\mathrm{add}` reads the lower value as the left operand; to match the order in which the shapes are written as well, one would need an extra device, such as an instruction that swaps the two values.

Let us see where the proof of Theorem 7.2 breaks down for `rightFirst`. In the addition case, the code of `rightFirst` runs $`G'(r)` on $`s` first, so if the right side fails, it gives the right side's error without looking at the left side. The source must give the left side's error when the left side fails. On inputs where both children fail, the branch “if $`l` fails with $`\mathrm{error}(d)`” of the proof becomes false. On inputs where both children succeed, the stack becomes $`a::b::s` and $`\mathrm{add}` computes $`b+a`. The value is the same by commutativity, but when the shapes differ the error is $`\mathrm{mismatch}(\mathrm{shape}\ b,\ \mathrm{shape}\ a)`, so the last branch becomes false too. The theorem below shows that the statement of Theorem 7.2 is false for `rightFirst`, using a single input: $`\mathrm{competing}`, $`ρ_A` and the empty stack. Like `not_equiv_of_observe` of Chapter 4, it applies the hypothesis to this input, turns both sides into observations with `observeStack`, and lets `decide` confirm by calculation that the two observations differ. `congrArg f h` applies the same function $`f` to both sides of an equation $`h:u=v` to obtain $`f(u)=f(v)`. `revert` moves a hypothesis back into the goal as a premise, so that `decide` computes the whole implication.

```lean (name := rightFirst_wrong)
theorem rightFirst_wrong :
    ¬ ∀ (ρ : Env) (e : Expr) (s : Stack),
        run ρ (rightFirst e) s =
          match eval ρ e with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d) := by
  intro h
  have same := congrArg observeStack (h ρA competing [])
  revert same
  decide
```

Chapter 3 showed that the rules for evaluating from the right are just as deterministic. So one may well define a language that evaluates from the right, and there is a translation that suits such a language. The conclusion of this chapter is not “left first is the right order” but “the order of translation must follow the order that the source semantics promised”. In Chapter 2 the source of this book promised to evaluate from the left and to write the left shape first, so the translation too must emit the code of the left child first and read the value pushed first as the left operand.

# Boundary cases
%%%
tag := "boundary-cases"
%%%

Just as Section 10.1 of the _Hitchhiker’s Guide_ tested a definition with four "bizarre but interesting" triples, let us test what Theorem 7.3 says at the extremes with four statements. Predict on paper whether each statement is true or false before reading on. In the first, second and fourth statements $`s=[]`.

1. $`\mathrm{run}\ ρ_A\ (G(\mathrm{opt}(E))++[\mathrm{add}])\ []=\mathrm{error}(\mathrm{stackUnderflow}(2))`
1. $`\mathrm{run}\ ρ_D\ (G(\mathrm{opt}(E))++[\mathrm{add}])\ []=\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`
1. For every $`ρ`, $`s` and $`k`, $`\mathrm{run}\ ρ\ (G(E)++k)\ s=\mathrm{run}\ ρ\ (G(\mathrm{opt}(E))++k)\ s`
1. $`\mathrm{run}\ ρ_D\ ([\mathrm{transpose}]++(G(\mathrm{opt}(E))++[\mathrm{add}]))\ []=\mathrm{error}(\mathrm{eval}(\mathrm{mismatch}(3×1,\,2×3)))`

*1 is true.* The source succeeds with $`S`, so by Theorem 7.3 the continuation code $`[\mathrm{add}]` starts on $`[S]`, finds only one value there, and fails with $`\mathrm{stackUnderflow}(2)`. The whole run ends in a stack underflow, but by the corollary in §7.3 the generated code never underflows the stack. So the cause lies in the caller's code. Looking only at the result of the run, without Theorem 7.3, we cannot tell whether the $`\mathrm{add}` of the generated code or the caller's $`\mathrm{add}` failed.

*2 is true.* In $`ρ_D` the same continuation code does not start, because the source fails first with $`\mathrm{mismatch}(3×1,\,2×3)`. Had the continuation $`\mathrm{add}` run, it would have found a single value, pushed onto the empty stack, and underflowed as in statement 1, but that failure does not happen. The source's error hides the error of the caller's code. What appears in the result of a run is always the _first_ error.

*3 is true.* The two codes have different numbers of instructions, five and three, and their stacks differ during the run. In the table of §7.1, the run of $`G(E)` passed through $`[τ(S),D]` once more. But by Theorem 7.3, and by the theorem without optimization obtained by removing its third line, both sides equal “$`\mathrm{run}\ ρ\ k\ (m::s)` if $`\mathrm{eval}\ ρ\ E` is $`\mathrm{ok}(m)`, and $`\mathrm{error}(\mathrm{eval}(d))` if it is $`\mathrm{error}(d)`”. No stack and no continuation code lets the caller tell the two codes apart. The “same” of this chapter's theorems means that what is handed to the caller is the same, not that intermediate states or running times are the same. It is the same limitation as that of the $`≈` of Chapter 4, which compared only final results.

*4 is false.* The caller's preparation code $`[\mathrm{transpose}]` comes before the generated code. On the empty stack $`\mathrm{transpose}` fails with $`\mathrm{stackUnderflow}(1)`, and by the corollary of Chapter 6 none of the instructions after it runs. The source's error never gets a chance to appear. Theorem 7.3 is a theorem about runs that _start_ at the generated code. If preparation code $`p` comes first, you must first cut $`p` off with Theorem 6.3 and know separately that $`p` succeeded before you can use Theorem 7.3. If the preparation code is $`[\mathrm{push}\ B]`, which pushes one value, then $`p` succeeds and the same run ends with the source's error. This general statement is `reject` in the homework [C07-REJECT](chapter-07/index.html#C07-REJECT).

```lean (name := prepare)
#guard observeStack (run ρD ([.transpose] ++ (compile (opt bigE) ++ [.add])) []) ==
  .error (.stackUnderflow 1)
#guard observeStack (run ρD ([.push B] ++ (compile (opt bigE) ++ [.add])) []) ==
  .error (.eval (.shapeMismatch (3, 1) (2, 3)))
```

Putting the four statements together: Theorem 7.3 divides a whole run into three parts, the caller's preparation, the generated code and the caller's continuation code, and determines the result of the middle part from the source alone. If the first part fails, the theorem has no place to apply. The theorem does not prevent failures of the last part for us. Instead, it says exactly which stack the last part receives, or that it receives none at all.

# What this book has not proved
%%%
tag := "not-proved"
%%%

What this book has proved is that one translation of one small language is right. Let us be clear about the distance to real compilers. Real JAX traces a Python function to build an intermediate representation called a jaxpr. JAX lowers the jaxpr to StableHLO, which the XLA compiler then optimizes and compiles, through several stages, into device-specific code. Each stage has its own representation, and each stage needs a theorem that corresponds to Theorem 7.2 of this chapter. Chaining those theorems repeats many times the way Theorem 7.3 chained Theorem 5.2 and Theorem 7.2, but the representations and meanings between stages are far more complex. A representative example of proving such a whole compiler is the C compiler CompCert (Leroy, “Formal verification of a realistic compiler”, _Communications of the ACM_ 52(7), 2009). Leroy's lectures, which this chapter followed, show the first step of that proof on a language of the same size as the one in this chapter.

There are three more things that we left out of scope. The first is cost. Theorem 7.3 speaks only about results, not about the number of instructions, running time or memory use. It is a fact that $`G(\mathrm{opt}(E))` has two fewer instructions than $`G(E)`, but the claim “optimization makes the run faster” can only be stated once a cost model is defined. The second is the representation of numbers. The matrix entries of this book are exact integers, and their addition is associative and commutative. Real accelerators use floating point, so changing the order of computation can change the value, and the very reason why the values on successful inputs agreed in §7.5 breaks down. The third is the model of the machine. The machine of this chapter has no registers and no memory addresses, and its stack has no length limit. To go down to a real machine, one must put each of these into the model and rebuild the theorems about translation.

One more remark about the form of the theorems. Theorems 7.2 and 7.3 are equations, not implications. For the generated code alone, Theorem 7.2 therefore gives conclusions in both directions. Not only does the code succeed when the source succeeds; it also follows that if the generated code ended with $`\mathrm{ok}(m::s)`, then the source succeeded with $`m`, because the result in the error case is not an $`\mathrm{ok}`. This statement is possible because both the source and the machine are given as deterministic functions. For a nondeterministic language, or a language with runs that do not terminate, the two directions must be proved separately, and the simulation techniques for this are beyond the scope of this book. Leroy's lectures and the CompCert paper mentioned above cover those techniques.

```lean
theorem compile_ok_source (ρ : Env) (e : Expr) (s : Stack) (m : Matrix)
    (h : run ρ (compile e) s = .ok (m :: s)) : eval ρ e = .ok m := by
  rw [compile_stack] at h
  cases he : eval ρ e with
  | error d => rw [he] at h; cases h
  | ok m' => rw [he] at h; cases h; rfl
```

The reverse reading stops at the boundary of the generated code. Once a continuation $`k` runs, the final stack is the result of $`k`, and it need not show the source's value. In the examples below the source $`⟨D⟩` succeeds with $`D`, a 3×1 matrix, but after the continuation $`[\mathrm{transpose}]` the stack holds $`τ(D)`, a 1×3 matrix. Theorem 7.3 says how to compute the final result from the source's result, not how to recover the source's result from the final one.

```lean
example : run ρA (compile (.lit D) ++ [.transpose]) [] = .ok [transpose D] := rfl

example : eval ρA (.lit D) = .ok D := rfl

example : transpose D ≠ D := fun h => by
  have rows := congrArg Matrix.rows h
  revert rows
  decide
```

Now let us return to the question posed at the start of the book. If we rewrite an expression that computes matrices and translate it into stack instructions, how do we prove that on success it passes the same matrix to the next instruction and on failure it reports the same first error? Theorem 7.3 states exactly that question. Each phrase of the question corresponds to a part of the theorem.

:::table +header
*
  * Phrase of the question
  * In Theorem 7.3
  * Chapter that supplied the ground
*
  * If we rewrite an expression
  * $`\mathrm{opt}(e)`, and $`\mathrm{eval}\ ρ\ (\mathrm{opt}(e))=\mathrm{eval}\ ρ\ e` in the third line
  * Chapter 5 (Theorem 5.2, and beneath it the law $`τ(τ(m))=m` of Chapter 1)
*
  * and translate it into stack instructions
  * $`G(\cdot)` and $`\mathrm{run}`, Theorem 7.2 in the second line
  * The machine of Chapter 6, the translation of this chapter
*
  * it passes the same matrix to the next instruction
  * $`\mathrm{run}\ ρ\ k\ (m::s)`
  * Theorem 6.3 of Chapter 6 (first line)
*
  * and reports the same first error
  * $`\mathrm{error}(\mathrm{eval}(d))`, where $`d` is the first error of the source
  * Left-first evaluation of Chapter 2
:::

The proof began with a single coordinate in Chapter 1. The fact that $`(i,j)` comes back to itself via $`(j,i)` became the matrix law $`τ(τ(m))=m`, and in Chapters 4 and 5 that law became, through Lemma 4.3, Theorem 5.2 for the whole optimizer. Chapter 2 decided which error is the result when an addition fails, and that promise decided the order of translation in §7.5 of this chapter. Theorem 6.3 of Chapter 6 became the knife that cuts instruction sequences, and it was used in the proofs of Theorems 7.2 and 7.3. The last theorem stood in three lines without a new induction, because each earlier chapter had proved just one thing.

# Lean constructs introduced in this chapter
%%%
tag := "constructs-compiler"
%%%

We do not explain again the constructs used in earlier chapters (`induction … generalizing`, `cases … with`, `change`, `rw`, `simp only`, `decide`, `fail_if_success`, `#guard`, `#print axioms` and so on).

:::table +header
*
  * Kind
  * Name
  * One-line description
*
  * Tactic
  * `calc`
  * Writes a chain of equations with a justification on each line. `_` is the right-hand expression of the previous line.
*
  * Tactic
  * `t₁ <;> t₂`
  * Applies `t₂` to every goal that `t₁` leaves.
*
  * Tactic
  * `revert h`
  * Moves the hypothesis `h` back into the goal as a premise. Used to compute a whole implication with `decide`.
*
  * Definition or theorem
  * `List.append_assoc`
  * `(p ++ q) ++ r = p ++ (q ++ r)`. Moves the seam to be cut with Theorem 6.3 to the front.
*
  * Definition or theorem
  * `congrArg`
  * Obtains `f u = f v` from an equation `u = v`.
*
  * Declaration
  * `match` inside a statement
  * Splits the conclusion according to the constructor of a computed value. Each statement gets its own auxiliary function, so in a different file `rfl` may be needed after `rw`.
:::

The proofs in the folds of §7.4 and §7.5 use a few tactics that the main text does not: `by_cases` (splits into the case where a proposition is true and the case where it is false), `subst` (eliminates a variable using a hypothesis that is an equation about it), `congr` (reduces an equation whose two sides are built with the same constructor to equations between the arguments) and `funext` (obtains an equation of functions by showing that two functions agree on every argument).

Finally, we check the axioms that the central results of this chapter rely on. The three lines correspond to Theorem 7.2, its corollary and Theorem 7.3.

```lean (name := axioms)
#print axioms compile_stack
#print axioms compile_no_underflow
#print axioms optimized_after
```

```leanOutput axioms
'Chapter07.compile_stack' depends on axioms: [propext]
```

```leanOutput axioms
'Chapter07.compile_no_underflow' depends on axioms: [propext]
```

```leanOutput axioms
'Chapter07.optimized_after' depends on axioms: [propext]
```

All three theorems are reported to rely only on `propext`. It is a standard axiom of Lean's core, the same one that `opt_equiv` of Chapter 5 relies on. This chapter adds no new axioms.

The practice problems of this chapter are in the [Exercises](chapter-07/index.html#ch07-exercises) and [Homework](chapter-07/index.html#ch07-homework) sections.

# Exercises
%%%
tag := "ch07-exercises"
number := false
%%%

To prepare the practice files and run the checker, follow the guide at the head of [Chapter 1's exercises](chapter-01/index.html#ch01-exercises). Draw the stacks on paper before you fill in observed values.

## C07-PREDICT · Three saved stacks
%%%
tag := "C07-PREDICT"
%%%

In an environment with $`x=A`, the caller appends $`\mathrm{add}` after the code of the folded $`E`. When the generated code ends, $`S` lies on top of the stack, and below it is the stack that the caller saved. For the three saved stacks $`[A]`, $`[]` and $`[D]`, first predict the final observation on paper, then fill in `savedA`, `savedNone` and `savedD`. In every case the generated code succeeds (Theorem 7.2). If something fails, it is the continuation $`\mathrm{add}`.

Next, the right side of `predict_same` runs the same code with $`x=D` and an empty saved stack. Check that the two runs give the same observation, and write on paper whether the instruction that raised each error is the $`\mathrm{add}` of the generated code or the $`\mathrm{add}` of the continuation code.

```
cp -n exercises/07/C07-PREDICT.lean MyC07Predict.lean
python3 check_exercise.py C07-PREDICT MyC07Predict.lean
```

[Solution](chapter-07/index.html#sol-C07-PREDICT)

:::disclosure
Hint · The two values the continuation `add` reads

In all three cases, the stack at the end of the generated code is $`S` on top of the saved stack. The continuation $`\mathrm{add}` reads the top $`S` as the right operand and the value below it as the left operand. Once you have filled in the values, `decide` checks each equation by calculation.
:::

## C07-RESUME · An implementation that loses the continuation code
%%%
tag := "C07-RESUME"
%%%

`buggy` appends a transpose after the code of the folded expression but throws away the `k` that the caller gave. First, for $`e=⟨D⟩`, $`s=[]` and $`k=[\mathrm{add}]`, fill in what `buggy` actually returns (`buggyResult`) and the result expected when $`k` runs too (`expectedResult`). Next, show that the structures of the instruction sequences differ, as the negation of an equation, `buggy_code_differs`. Finally, repair `program` and prove the structural equation of the instruction sequence, `program_code`, and the equation about running it, `resume`.

```
cp -n exercises/07/C07-RESUME.lean MyC07Resume.lean
python3 check_exercise.py C07-RESUME MyC07Resume.lean
```

[Solution](chapter-07/index.html#sol-C07-RESUME)

:::disclosure
Hint 1 · Where $`k` goes

Read the right-hand side of `program_code`. All of $`k` must come after the transpose instruction.
:::

:::disclosure
Hint 2 · Using Theorem 7.3

Unfold `program`, use Theorem 7.3 (`optimized_after`) with the continuation code `.transpose :: k`, and change what the `match` inspects with the hypothesis `h`. What remains is one step of execution.
:::

## C07-RIGHT · Where the right code starts
%%%
tag := "C07-RIGHT"
%%%

Run $`\mathrm{nested}=⟨B⟩+(x+⟨B⟩)` from §7.2 on the initial stack $`[D]` with $`x=A`. Fill in `beforeRight` with the stack just before the code of the right operand starts, and `finalNested` with the final stack. Then show with Theorem 7.2 that, on any initial stack, the generated code pushes only one value on that stack (`nested_pushes_one`).

```
cp -n exercises/07/C07-RIGHT.lean MyC07Right.lean
python3 check_exercise.py C07-RIGHT MyC07Right.lean
```

[Solution](chapter-07/index.html#sol-C07-RIGHT)

:::disclosure
Hint · How to use Theorem 7.2

After `rw [compile_stack]`, once `eval ρA nested` computes, the `match` reduces to its success branch. That value is the witness for the existential statement.
:::

## C07-ORDER · `rightFirst` seen through one addition
%%%
tag := "C07-ORDER"
%%%

$`x+⟨B⟩` has only one addition. Fill in `leftFirstError` and `rightFirstError` with the results of the two generators for $`x=D`, and write on paper which of the two changes of §7.5 (the child translated first, the order in which operands are read from the stack) causes their difference.

```
cp -n exercises/07/C07-ORDER.lean MyC07Order.lean
python3 check_exercise.py C07-ORDER MyC07Order.lean
```

[Solution](chapter-07/index.html#sol-C07-ORDER)

:::disclosure
Hint · Both leaves succeed

In $`ρ_D` both $`x` and $`⟨B⟩` produce values. Can the choice of which child to translate first change the first error, then? Draw the stack just before $`\mathrm{add}` in both codes.
:::

## C07-PLAIN · Theorem 7.3 without optimization
%%%
tag := "C07-PLAIN"
%%%

Removing the third line of the `calc` of Theorem 7.3, the one that uses the equivalence of Chapter 5, gives the same theorem for unoptimized code. Prove `compile_after` with `calc`, using only Theorems 6.3 and 7.2.

```
cp -n exercises/07/C07-PLAIN.lean MyC07Plain.lean
python3 check_exercise.py C07-PLAIN MyC07Plain.lean
```

[Solution](chapter-07/index.html#sol-C07-PLAIN)

:::disclosure
Hint · Two sides that look the same on screen

Follow the `calc` of §7.4, but delete `opt`. If in the second line a goal remains after `rw [compile_stack]` even though the two sides look identical, reread the story of the `match` auxiliary functions at the end of §7.4.
:::

# Homework
%%%
tag := "ch07-homework"
number := false
%%%

These homework problems extend the caller's code and the language.

## C07-REJECT · A source error after preparation code
%%%
tag := "C07-REJECT"
%%%

The caller places preparation code `setup`, the code of the folded expression and continuation code `k`, in that order. Under the hypothesis (`ready`) that `setup` succeeds and leaves the stack `prepared`, prove that if the source fails, the whole run gives that source error. First prove `reject`. Using `rw [optimized_after]` on the first goal right away fails. Look at which code `run` runs first right now, and mark where Theorem 6.3 and where Theorem 7.3 are needed. Then show, with $`x=D`, the preparation code $`[\mathrm{transpose}]` and the empty initial stack, that without `ready` the same conclusion is false (`ready_needed`).

```
cp -n exercises/07/C07-REJECT.lean MyC07Reject.lean
python3 check_exercise.py C07-REJECT MyC07Reject.lean
```

[Solution](chapter-07/index.html#sol-C07-REJECT)

:::disclosure
Hint 1 · Cut off the preparation code first

Cut between `setup` and the rest with Theorem 6.3 (`run_append`), and substitute the result of `setup` using `ready`. The remaining run starts at `prepared`.
:::

:::disclosure
Hint 2 · Falsity by calculation

As in `rightFirst_wrong` of §7.5, apply the hypothesis to one input, compare observations with `congrArg observeStack`, then compute with `revert` and `decide`.
:::

## C07-SCALE · Translating scalar multiplication
%%%
tag := "C07-SCALE"
%%%

This extension adds $`a·e`, with an integer factor $`a`, to the source and the machine. It is homework for readers who keep following the scalar-multiplication thread. The extended source `SExpr` and `seval` come from Chapter 2, the traversal `sopt` from Chapter 5, and the extended instructions `ScaleInstr`, `stepScale` and `runScale` from Chapter 6. The extension of Theorem 6.3 (the Chapter 6 homework [C06-APPEND](chapter-06/index.html#C06-APPEND)) and the fact that `sopt` preserves values (it follows from `swalk_value` of the Chapter 5 homework [C05-SCALE](chapter-05/index.html#C05-SCALE) together with the local law of `scancel`) are results of earlier homework, so the starter file writes them as the propositions `ScaleAppend` and `SoptPreserves` and takes them as hypotheses. The solution at the end of the chapter also proves both, so the extended theorem finally holds without hypotheses. What this chapter owns is the new clause of the translation, $`G(a·e)=G(e)++[\mathrm{scale}\ a]`, and the new branches of Theorems 7.2 and 7.3.

First fill in the new clause of `scompile`. The other four clauses are as in Definition 7.1, and the existing instructions are wrapped in `base`. Next prove the new branch of Theorem 7.2. The other branches are the same as in the proof in the main text. In the new branch, split into the case where the child fails and the case where it succeeds. Check that when the child succeeds, $`\mathrm{scale}\ a` runs only by the rule for a non-empty stack. Then obtain the extension of Theorem 7.3, `soptimized_after`, without a new induction. Follow the three lines of the `calc` in the main text, and write down which theorem each line uses. Finally, look at the factor 0. For $`x=D`, the code of $`0·(x+⟨B⟩)` does not produce a zero matrix. The extended machine uses the same stacks and errors, so read the result with `observeStack` from the main text. Fill in the result in `zeroOnD`, and write in one sentence at which rule it departs from the “computation that returns a zero matrix unconditionally” of the Chapter 3 homework.

```
cp -n exercises/07/C07-SCALE.lean MyC07Scale.lean
python3 check_exercise.py C07-SCALE MyC07Scale.lean
```

[Solution](chapter-07/index.html#sol-C07-SCALE)

:::disclosure
Hint 1 · The new branch has the shape of the transpose branch

The code $`G(a·e)` also appends one instruction after the child's code. As in the transpose branch, cut with `append`, use the child's induction hypothesis at the same stack `s`, then split on the result of `seval ρ c`.
:::

:::disclosure
Hint 2 · Using theorems taken as hypotheses

`append` and `preserve` are hypotheses that give equations, so use them where a theorem name would go, as in `rw [append]` and `rw [preserve]`. In the second line, `rw [scompile_stack append]` uses a `match` from the same file, so it closes the goal on its own.
:::

# Solutions
%%%
tag := "ch07-solutions"
number := false
%%%

## C07-PREDICT
%%%
tag := "sol-C07-PREDICT"
%%%

With the saved stack $`[A]`, the continuation $`\mathrm{add}` adds the lower $`A` as the left operand and the upper $`S` as the right operand, leaving $`A+S`. Its first row is $`−2−1`, $`−1+0`, $`0+1`, so $`A+S=[[−3,−1,1],[3,5,7]]`. With the empty saved stack only $`S` is there, so $`\mathrm{add}` cannot pop two values. With the saved stack $`[D]`, the left $`D` (3×1) and the right $`S` (2×3) have different shapes. The two errors in `predict_same` give the same observation, but different instructions raise them. The error on the left-hand side of that equation is raised by the continuation $`\mathrm{add}`; the $`\mathrm{add}` of the generated code added $`A` and $`B` and succeeded. On the right, the $`\mathrm{add}` of the generated code fails while adding $`D` and $`B`, and the continuation $`\mathrm{add}` does not run. The observed values alone cannot tell which instruction raised the error. Theorem 7.3 tells them apart by dividing the run into two parts.

```lean -keep
def trial (s : Stack) : Observation :=
  observeStack (run ρA (compile (opt bigE) ++ [.add]) s)

def savedA : Observation := .ok [((2, 3), [[-3, -1, 1], [3, 5, 7]])]

def savedNone : Observation := .error (.stackUnderflow 2)

def savedD : Observation := .error (.eval (.shapeMismatch (3, 1) (2, 3)))

theorem predict_savedA : trial [A] = savedA := by decide

theorem predict_savedNone : trial [] = savedNone := by decide

theorem predict_savedD : trial [D] = savedD := by decide

theorem predict_same :
    trial [D] = observeStack (run ρD (compile (opt bigE) ++ [.add]) []) := by decide
```

## C07-RESUME
%%%
tag := "sol-C07-RESUME"
%%%

`buggy` pushes $`D`, transposes it, and ends leaving the single value $`τ(D)` (1×3). If $`k` runs too, $`\mathrm{add}` runs on top of that single $`τ(D)` and fails with $`\mathrm{stackUnderflow}(2)`. The two instruction sequences are $`[\mathrm{push}\ D,\ \mathrm{transpose}]` and $`[\mathrm{push}\ D,\ \mathrm{transpose},\ \mathrm{add}]`, and they differ in the third position. `resume` uses Theorem 7.3 with the continuation code `.transpose :: k` and substitutes the hypothesis that the source succeeds with $`m`. What remains, `run ρ (.transpose :: k) (m :: s)`, is a single step of execution, so it computes by definition.

```lean -keep
def buggy (e : Expr) (_k : List Instr) : List Instr :=
  compile (opt e) ++ [.transpose]

def buggyResult : Observation := .ok [((1, 3), [[2, 1, 0]])]

def expectedResult : Observation := .error (.stackUnderflow 2)

theorem buggy_result :
    observeStack (run ρA (buggy (.lit D) [.add]) []) = buggyResult := by decide

theorem expected_result :
    observeStack (run ρA (compile (opt (.lit D)) ++ (.transpose :: [.add])) []) =
      expectedResult := by decide

theorem buggy_code_differs :
    buggy (.lit D) [.add] ≠ compile (opt (.lit D)) ++ (.transpose :: [.add]) := by
  intro h
  cases h

def program (e : Expr) (k : List Instr) : List Instr :=
  compile (opt e) ++ (.transpose :: k)

theorem program_code (e : Expr) (k : List Instr) :
    program e k = compile (opt e) ++ ([.transpose] ++ k) := by
  rfl

theorem resume (ρ : Env) (e : Expr) (m : Matrix) (h : eval ρ e = .ok m)
    (s : Stack) (k : List Instr) :
    run ρ (program e k) s = run ρ k (transpose m :: s) := by
  rw [program, optimized_after, h]
  rfl
```

## C07-RIGHT
%%%
tag := "sol-C07-RIGHT"
%%%

Just before the right code starts, $`\mathrm{push}\ B` has run once, so the stack is $`[B,D]`. In the final stack, the outer $`\mathrm{add}` places $`B+S=[[0,1,2],[3,4,5]]` on top of $`D`. In `nested_pushes_one`, `eval ρA nested` succeeds, so the first branch of Theorem 7.2 gives $`m::s`.

```lean -keep
def beforeRight : Observation :=
  .ok [((2, 3), [[1, 1, 1], [1, 1, 1]]), ((3, 1), [[2], [1], [0]])]

def finalNested : Observation :=
  .ok [((2, 3), [[0, 1, 2], [3, 4, 5]]), ((3, 1), [[2], [1], [0]])]

theorem right_start : observeStack (run ρA [.push B] [D]) = beforeRight := by decide

theorem nested_final : observeStack (run ρA (compile nested) [D]) = finalNested := by
  decide

theorem nested_pushes_one (s : Stack) :
    ∃ m, run ρA (compile nested) s = .ok (m :: s) := by
  rw [compile_stack]
  exact ⟨_, rfl⟩
```

## C07-ORDER
%%%
tag := "sol-C07-ORDER"
%%%

Both leaves succeed, so the choice of which child to translate first does not change the result for this expression. The difference comes from $`\mathrm{add}` reading the lower value as the left operand. `compile` pushes $`D` first and gives $`\mathrm{mismatch}(3×1,\,2×3)`, the same as the source; `rightFirst` pushes $`B` first, so $`B` becomes the left operand and it gives $`\mathrm{mismatch}(2×3,\,3×1)`.

```lean -keep
def leftFirstError : Observation := .error (.eval (.shapeMismatch (3, 1) (2, 3)))

def rightFirstError : Observation := .error (.eval (.shapeMismatch (2, 3) (3, 1)))

theorem compile_order :
    observeStack (run ρD (compile sumExpr) []) = leftFirstError := by decide

theorem rightFirst_order :
    observeStack (run ρD (rightFirst sumExpr) []) = rightFirstError := by decide
```

## C07-PLAIN
%%%
tag := "sol-C07-PLAIN"
%%%

The first line of the `calc` is Theorem 6.3 and the second is Theorem 7.2. The third splits on the result of the source and computes $`>>=`. The learner's file is a different file from the one with Theorem 7.2, so the two `match` expressions in the second line become different auxiliary functions, and `rfl` is needed once more after `rw [compile_stack]`. In the same file, as in this chapter of the book, `rw` alone closes the goal and no goal is left, so a separate `rfl` would be an error. The `<;> rfl` in the solution below applies `rfl` only to the goals that `rw` leaves, so it fits both cases.

```lean -keep
theorem compile_after (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile e ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error d => .error (.eval d) := by
  calc run ρ (compile e ++ k) s
      = (run ρ (compile e) s >>= run ρ k) := run_append ρ _ k s
    _ = ((match eval ρ e with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d)) >>= run ρ k) := by rw [compile_stack] <;> rfl
    _ = _ := by cases eval ρ e <;> rfl
```

## C07-REJECT
%%%
tag := "sol-C07-REJECT"
%%%

The code that runs first is `setup`. Theorem 6.3 cuts between `setup` and the rest, and `ready` substitutes the result of `setup`. The remaining run is `compile (opt e) ++ k` starting at `prepared`, and Theorem 7.3 together with `h` gives the source error. In `ready_needed`, $`E` fails in $`ρ_D` with $`\mathrm{mismatch}(3×1,\,2×3)`, but the preparation code $`\mathrm{transpose}` fails first on the empty stack.

```lean -keep
theorem reject (ρ : Env) (e : Expr) (d : EvalError) (h : eval ρ e = .error d)
    (s prepared : Stack) (setup k : List Instr)
    (ready : run ρ setup s = .ok prepared) :
    run ρ (setup ++ (compile (opt e) ++ k)) s = .error (.eval d) := by
  rw [run_append, ready]
  change run ρ (compile (opt e) ++ k) prepared = _
  rw [optimized_after, h]

theorem ready_needed :
    ¬ ∀ (ρ : Env) (e : Expr) (d : EvalError) (s : Stack) (setup k : List Instr),
        eval ρ e = .error d →
          run ρ (setup ++ (compile (opt e) ++ k)) s = .error (.eval d) := by
  intro h
  have claim := h ρD bigE (.shapeMismatch (3, 1) (2, 3)) [] [.transpose] [.add] rfl
  have seen := congrArg observeStack claim
  revert seen
  decide
```

## C07-SCALE
%%%
tag := "sol-C07-SCALE"
%%%

The new clause runs the child's code, which pushes a value, and then multiplies that single value by the factor. The new branch of Theorem 7.2 cuts between the child's code and $`[\mathrm{scale}\ a]` with `append`, and uses the child's induction hypothesis at the same stack $`s`. If the child fails, $`>>=` passes the error on unchanged. If it succeeds, $`\mathrm{scale}\ a` runs one step on $`m::s`. In the extension of Theorem 7.3, the first line uses the extension of Theorem 6.3 (`append`), the second the extension of Theorem 7.2 (`scompile_stack`), and the third the preservation of values by `sopt` (`preserve`). The code with factor 0 gives $`\mathrm{mismatch}(3×1,\,2×3)`, because the addition in the child fails first: $`\mathrm{scale}\ 0` runs only after the child's code has succeeded and pushed a value. A computation that returns a zero matrix unconditionally departs from Chapter 3's error rule for scalar multiplication (which passes on the child's error). The last three theorems fill the two hypotheses. `scale_append_holds` repeats the induction of [C06-APPEND](chapter-06/index.html#C06-APPEND), and `sopt_preserves` first proves the local law of `scancel` and then preservation by structural induction, as `swalk_value` does in [C05-SCALE](chapter-05/index.html#C05-SCALE). With both, `soptimized_after_closed` holds without hypotheses.

```lean -keep
def ScaleAppend : Prop :=
  ∀ (ρ : Env) (first second : List ScaleInstr) (stack : Stack),
    runScale ρ (first ++ second) stack = (runScale ρ first stack >>= runScale ρ second)

def SoptPreserves : Prop :=
  ∀ (ρ : Env) (e : SExpr), seval ρ (sopt e) = seval ρ e

def scompile : SExpr → List ScaleInstr
  | .lit m => [.base (.push m)]
  | .var x => [.base (.load x)]
  | .trans e => scompile e ++ [.base .transpose]
  | .add l r => scompile l ++ scompile r ++ [.base .add]
  | .scale a e => scompile e ++ [.scale a]

theorem scompile_stack (append : ScaleAppend) (ρ : Env) (e : SExpr) (s : Stack) :
    runScale ρ (scompile e) s =
      match seval ρ e with
      | .ok m => .ok (m :: s)
      | .error d => .error (.eval d) := by
  induction e generalizing s with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    rw [scompile, append, ih]
    simp only [seval]
    cases seval ρ c <;> rfl
  | add l r ihL ihR =>
    rw [scompile, List.append_assoc, append, ihL]
    simp only [seval]
    cases seval ρ l with
    | error d => rfl
    | ok a =>
      change runScale ρ (scompile r ++ [.base .add]) (a :: s) = _
      rw [append, ihR]
      cases seval ρ r with
      | error d => rfl
      | ok b =>
        change runScale ρ [.base .add] (b :: a :: s) =
          match addMatrices a b with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d)
        simp only [runScale, stepScale, step]
        cases addMatrices a b <;> rfl
  | scale a c ih =>
    rw [scompile, append, ih]
    simp only [seval]
    cases seval ρ c <;> rfl

theorem soptimized_after (append : ScaleAppend) (preserve : SoptPreserves)
    (ρ : Env) (e : SExpr) (s : Stack) (k : List ScaleInstr) :
    runScale ρ (scompile (sopt e) ++ k) s =
      match seval ρ e with
      | .ok m => runScale ρ k (m :: s)
      | .error d => .error (.eval d) := by
  calc runScale ρ (scompile (sopt e) ++ k) s
      = (runScale ρ (scompile (sopt e)) s >>= runScale ρ k) := append ρ _ k s
    _ = ((match seval ρ (sopt e) with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d)) >>= runScale ρ k) := by
        rw [scompile_stack append]
    _ = _ := by
        rw [preserve]
        cases seval ρ e <;> rfl

def zeroScaled : SExpr := .scale 0 (.add (.var "x") (.lit B))

def zeroOnD : Observation := .error (.eval (.shapeMismatch (3, 1) (2, 3)))

theorem zeroScaled_onD :
    observeStack (runScale ρD (scompile zeroScaled) []) = zeroOnD := by
  decide

theorem zeroScaled_onA :
    observeStack (runScale ρA (scompile zeroScaled) []) =
      .ok [((2, 3), [[0, 0, 0], [0, 0, 0]])] := by
  decide

theorem scale_append_holds : ScaleAppend := by
  intro ρ first second stack
  induction first generalizing stack with
  | nil => rfl
  | cons instr code ih =>
    simp only [List.cons_append, runScale]
    cases stepScale ρ instr stack with
    | error reason => rfl
    | ok next => exact ih next

theorem sopt_preserves : SoptPreserves := by
  intro ρ e
  have law :
      ∀ c, seval ρ (Chapter05.scancel c) = (seval ρ c).map Chapter01.transpose := by
    intro c
    cases c with
    | trans d =>
      change seval ρ d = ((seval ρ d).map Chapter01.transpose).map Chapter01.transpose
      cases seval ρ d with
      | error δ => rfl
      | ok m =>
        change Except.ok m = Except.ok (Chapter01.transpose (Chapter01.transpose m))
        rw [Chapter01.transpose_twice]
    | lit m => rfl
    | var x => rfl
    | add l r => rfl
    | scale a e => rfl
  induction e with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    change seval ρ (Chapter05.scancel (Chapter05.swalk Chapter05.scancel c)) =
      (seval ρ c).map Chapter01.transpose
    rw [law]
    change (seval ρ (sopt c)).map Chapter01.transpose = _
    rw [ih]
  | add l r ihL ihR =>
    change seval ρ (.add (sopt l) (sopt r)) = _
    simp only [seval]
    rw [ihL, ihR]
  | scale a c ih =>
    change (seval ρ (sopt c)).map (Chapter01.scaleMatrix a) = _
    rw [ih]
    rfl

theorem soptimized_after_closed (ρ : Env) (e : SExpr) (s : Stack) (k : List ScaleInstr) :
    runScale ρ (scompile (sopt e) ++ k) s =
      match seval ρ e with
      | .ok m => runScale ρ k (m :: s)
      | .error d => .error (.eval d) :=
  soptimized_after scale_append_holds sopt_preserves ρ e s k
```

```lean -show
end Chapter07
```
