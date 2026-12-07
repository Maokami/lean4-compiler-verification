import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Ch01
import ToyJaxBook.Ch02
import ToyJaxBook.Ch04
import ToyJaxBook.Ch05

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Composing correctness theorems" =>
%%%
tag := "ch06"
file := "chapter-06"
%%%

*Goals.* By the end of this chapter you can do the following.

* Compile an expression by hand and predict the final stack or the first error when its program runs on a given starting stack with a suffix (C06-PREDICT).
* Explain why `compile_correct` quantifies over the stack `s` and the suffix `k`, and which `s` and `k` each child's hypothesis receives in the addition case.
* Use `optimized_correct` to prove the contract of a program that keeps the caller's suffix (C06-RESUME).
* Combine `run_append`, `compile_correct` and `fold_value` to prove what a run returns when setup code precedes a failing expression (C06-WORKSHOP).

Toy JAX now has two languages. Chapter 2’s `Expr` trees mean what `eval` computes, and Chapter 4’s `fold_value` shows that the optimizer preserves that meaning. Chapter 5’s instruction lists mean what `run` computes, and `run_append` says how two lists combine. But in Chapter 5 you wrote a program for one sum by hand. Nothing yet produces the program for an arbitrary expression, and nothing guarantees that the program computes what its expression means.

This chapter adds the compiler. `compile` takes any Chapter 2 expression and produces its program. `compile_correct` states what is quantified over the environment, the stack and the suffix, and proves what the program hands on: if the expression evaluates to a matrix, the program pushes it on the stack and the suffix continues from there, so the final result is whatever the suffix returns; if evaluation fails, the run stops with that error wrapped in `VMError.eval` before the suffix starts. `optimized_correct` then puts the optimizer in front without another induction, and the exercises use the proved contract at new call sites. Keep a second question beside the instruction list as you work. When this piece of code finishes, what stack can the next instruction count on?

```lean -show
namespace Chapter06

open Chapter01 (Matrix sample column transpose)
open Chapter02 (Expr Env eval addMatrices inputs EvalError)
open Chapter04 (walk cancelPair fold_value)
open Chapter05 (Instr Stack run step run_append observeStack Observation)
```

# From a tree to instructions
%%%
tag := "ch06-s1"
%%%

A literal carries its matrix into a `push`. A variable becomes a `load` because its value depends on the environment at run time. For a transpose, emit the child before the operation. For an addition, emit the left child, the right child, then the operation. The right value will be on top when the VM pops its operands.

```lean
def compile : Expr → List Instr
  | .lit m => [.push m]
  | .var name => [.load name]
  | .trans e => compile e ++ [.transpose]
  | .add l r => compile l ++ compile r ++ [.add]

def doubled : Expr := .add (.trans (.trans (.var "y"))) (.lit column)
```

Let y be the column \[\[2\], \[1\], \[0\]\]. Write the instructions for `doubled`, then cross out the ones Chapter 4's double-transpose pass removes. Start with the 2×3 matrix `sample` on the stack. What does one extra transpose after the compiled expression leave behind?

::::disclosure
Trace the optimized program

The original starts with a load of y and two transposes. After optimization the whole prefix is load y, push column, add. The load puts y above sample. The push puts the literal above y. The sum is the 3×1 column \[\[4\], \[2\], \[0\]\], still above sample. The suffix turns only the sum into the row \[\[4, 2, 0\]\].

```lean (name := trace)
#eval observeStack (run (inputs sample column)
  (compile (Chapter04.walk Chapter04.cancelPair doubled) ++ [.transpose]) [sample])
```

```leanOutput trace
Chapter05.Observation.ok [((1, 3), [[4, 2, 0]]), ((2, 3), [[-2, -1, 0], [1, 2, 3]])]
```
::::

# Which child gets to fail first?
%%%
tag := "ch06-s2"
%%%

```lean
def competing : Expr :=
  .add (.add (.var "x") (.var "y")) (.add (.trans (.var "x")) (.var "y"))

def rightFirst : Expr → List Instr
  | .lit m => [.push m]
  | .var name => [.load name]
  | .trans e => rightFirst e ++ [.transpose]
  | .add l r => rightFirst r ++ rightFirst l ++ [.add]
```

Set x to the 2×3 sample and y to the 3×1 column. Both inner sums fail. Mark the first three instructions each generator emits and predict the ordered pair of shapes in each error. Could appending an extra add change either result?

::::disclosure
Compare the traces

The source starts with x + y. The compiler loads x, loads y and adds, reporting (2×3, 3×1). The reversed generator enters the right sum first. It loads y, loads x, then transposes x. Its next add sees y below the 3×2 transpose and reports (3×1, 3×2). Neither path reaches the extra add. Two equal-shaped successful inputs could hide this difference.

```lean (name := race)
#eval observeStack (run (inputs sample column) (compile competing ++ [.add]) [])
#eval observeStack (run (inputs sample column) (rightFirst competing ++ [.add]) [])
```

```leanOutput race
Chapter05.Observation.error (Chapter05.VMError.eval (Chapter02.EvalError.shapeMismatch (2, 3) (3, 1)))
```

```leanOutput race
Chapter05.Observation.error (Chapter05.VMError.eval (Chapter02.EvalError.shapeMismatch (3, 1) (3, 2)))
```
::::

# Strengthen the induction hypothesis
%%%
tag := "ch06-s3"
%%%

Try stating the theorem with an empty starting stack and no remaining instructions. In the addition case the right child starts with the left result already on the stack. The left child has the entire right program and the final add still to run. Write these two instantiations on paper before reading the proof.

```lean
theorem compile_correct (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile e ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error err => .error (.eval err) := by
  induction e generalizing s k with
  | lit m => rfl
  | var name => rfl
  | trans e ih =>
    simp only [compile, List.append_assoc, List.cons_append, List.nil_append, ih, eval]
    cases eval ρ e <;> rfl
  | add l r ihL ihR =>
    simp only [compile, List.append_assoc, List.cons_append, List.nil_append, ihL, eval]
    cases eval ρ l with
    | error err => rfl
    | ok a =>
      change run ρ (compile r ++ .add :: k) (a :: s) = _
      rw [ihR]
      cases eval ρ r with
      | error err => rfl
      | ok b =>
        change (do
          let next ← step ρ .add (b :: a :: s)
          run ρ k next) = match addMatrices a b with
            | .ok m => run ρ k (m :: s)
            | .error err => .error (.eval err)
        simp only [step]
        cases addMatrices a b <;> rfl
```

Here `s` contains previously saved values and `k` is the suffix. With an empty suffix, success pushes exactly one matrix on s. With an arbitrary suffix, the theorem gives that suffix the whole new stack and returns whatever the suffix returns, including underflow. On source failure the VM wraps the same reason and stops before k.

Induct on the expression, keeping s and k general. Each leaf takes one step. The transpose case gives the child the suffix `.transpose :: k`. In the addition case reassociate append to apply the left hypothesis with `compile r ++ .add :: k`. A left error ends the proof branch. A left value a lets the right hypothesis start at `a :: s` with suffix `.add :: k`. A right error propagates too. On two successes the VM sees `b :: a :: s`. Both sides call `addMatrices a b`, so its two outcomes settle the last cases. At each boundary the suffix receives exactly the stack described by Chapter 5’s sequencing law.

# Put the optimizer in front
%%%
tag := "ch06-s4"
%%%

```lean
theorem optimized_correct (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile (Chapter04.walk Chapter04.cancelPair e) ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error err => .error (.eval err) := by
  rw [compile_correct, Chapter04.fold_value]
```

Apply the compiler theorem to the rewritten tree. Its right-hand side now inspects the evaluation of that tree. Chapter 4’s `fold_value` rewrites this evaluation to the original one, including its error. This proves the whole pipeline's contract without another induction.

The theorem quantifies over every expression of this language, every environment (a total function from names to matrices), every initial stack and every suffix. Shapes may disagree and the stack may already contain values. Chapter 5’s run\_append explains sequencing. The two lemmas used as rewrites in the pipeline proof are compile\_correct and fold\_value.

## C06-PREDICT · One suffix, three stacks
%%%
tag := "C06-PREDICT"
%%%

Compile y with x = sample and y = column. Append add followed by transpose. Predict the complete final observation for each initial stack in top-first order. Use \[column, sample\] for `saved`, \[\] for `empty`, and \[sample\] for `wrongShape`. Which failures arise after the compiled prefix?

```
cp -n exercises/06/C06-PREDICT.lean MyPredict.lean
python3 check_exercise.py C06-PREDICT MyPredict.lean
```

[Solution](chapter-06/index.html#sol-C06-PREDICT)

:::disclosure
Hint 1 · Draw the stack after load

Prepend y to each starting stack.
:::

:::disclosure
Hint 2 · Read two values

Add needs a second value of the same shape. Transpose runs only if add succeeds.
:::

## C06-RESUME · Repair the handoff and prove it
%%%
tag := "C06-RESUME"
%%%

The starter compiles the optimized tree and transposes its result, but loses the caller's instructions. First take e = literal column, s = \[\] and k = \[add\]. Predict the starter's result and the required one. Repair `program` so its instruction list is the optimized compilation followed by transpose and every instruction in k. Prove `resume` for every successful source evaluation, stack and suffix.

The checker verifies both the instruction list and its execution. If your implementation needs its own argument for the list equality, prove `program_code` using the signature in the starter.

```
cp -n exercises/06/C06-RESUME.lean MyResume.lean
python3 check_exercise.py C06-RESUME MyResume.lean
```

[Solution](chapter-06/index.html#sol-C06-RESUME)

:::disclosure
Hint 1 · Find k in the generated list

Write the tail starting with the transpose instruction. Where does k belong? If you split on the suffix to build the list, try the same split to prove `program_code`. Then rewrite with that equality in the execution proof.
:::

:::disclosure
Hint 2 · Expose the optimized prefix

Unfold program and use optimized\_correct. Rewrite the match with your hypothesis h.
:::

## C06-WORKSHOP · Certify an error handler boundary
%%%
tag := "C06-WORKSHOP"
%%%

A caller places setup code before a failing source expression and cleanup code after it. Given that setup succeeds with stack prepared, prove that the whole run returns the wrapped source error. Why would the conclusion change if setup itself could fail first?

Try `rw [compile_correct]` at the initial goal. Lean cannot find a run starting with the compiled prefix. Which code does the current run execute first? Identify where Chapter 5’s sequencing theorem and Chapter 4’s evaluator equality are needed.

```
cp -n exercises/06/C06-WORKSHOP.lean My06Workshop.lean
python3 check_exercise.py C06-WORKSHOP My06Workshop.lean
```

On the first check, read `unsolved goals` and the target to the right of `⊢`. [Solution](chapter-06/index.html#sol-C06-WORKSHOP)

Run the commands from `pilot/` after `lake build Chapter06`. Replay the traces with `lake env lean Chapter06/Start.lean`. The compiler theorem now connects the evaluator, optimizer and VM for every source tree.

:::disclosure
Hint 1 · Split off the setup

Split off setup with Chapter 5’s run\_append and rewrite its result using ready.
:::

:::disclosure
Hint 2 · Use the compiler theorem

Apply the compiler theorem on the prepared stack. How does the evaluation inside the match differ from h?
:::

:::disclosure
Hint 3 · Recover the source evaluation

Recover the source evaluation using fold\_value. Now h selects the error branch.
:::

# What you built
%%%
tag := "ch06-s5"
%%%

You started with a matrix record and equalities checked by `rfl`. You now have every piece of a small verified compiler. Chapter 2’s `Expr` and `eval` define what a source program means, including its shape errors. Chapter 4’s optimizer `walk cancelPair` removes pairs of consecutive transposes, and `fold_value` proves that it preserves every result. Chapter 5’s `run` defines what an instruction list means, and `run_append` says how two lists combine. This chapter's `compile` translates trees into instructions.

`compile_correct` connects the two languages for every expression, environment, starting stack and suffix. `optimized_correct` composes it with `fold_value`, so for the whole pipeline, optimize then compile then run, a suffix `k` on a stack `s` either continues with the source expression's matrix pushed on `s`, or never starts because the source's first error is returned wrapped in `VMError.eval`. With an empty suffix the run ends with exactly that one extra matrix. A nonempty suffix can still fail on its own, for example with `stackUnderflow`. Along the way, Chapter 1’s transpose\_twice justified the optimizer, and the structural induction first used for Chapter 3’s eval\_rebuild carried each argument from one constructor to every tree.

# Solutions
%%%
tag := "ch06-solutions"
number := false
%%%

## C06-PREDICT
%%%
tag := "sol-C06-PREDICT"
%%%

The prefix always succeeds. With two saved values the suffix consumes the first, doubles the column and transposes the sum above sample. With none, add has only one operand. With sample alone, add takes sample on its left and column on its right.

```lean -keep
def saved : Observation := .ok [((1, 3), [[4, 2, 0]]), Chapter01.view Chapter01.sample]
def empty : Observation := .error (.stackUnderflow 2)
def wrongShape : Observation := .error (.eval (.shapeMismatch (2, 3) (3, 1)))
```

## C06-RESUME
%%%
tag := "sol-C06-RESUME"
%%%

The starter returns the row \[\[2, 1, 0\]\] alone. The required add sees that single row and raises underflow 2. Use the pipeline theorem with one more instruction in its suffix. Rewriting by h selects its success branch. A single VM step leaves the transposed value above the original s. For this implementation the instruction list equality holds by definition. Rewriting with it exposes the optimized prefix.

```lean -keep
def program (e : Expr) (k : List Instr) : List Instr :=
  compile (walk cancelPair e) ++ .transpose :: k

theorem program_code (e : Expr) (k : List Instr) :
    program e k = compile (walk cancelPair e) ++ (.transpose :: k) := by
  rfl

theorem resume (ρ : Env) (e : Expr) (m : Matrix) (h : eval ρ e = .ok m)
    (s : Stack) (k : List Instr) :
    run ρ (program e k) s = run ρ k (transpose m :: s) := by
  rw [program_code, optimized_correct, h]
  rfl
```

## C06-WORKSHOP
%%%
tag := "sol-C06-WORKSHOP"
%%%

Split off the setup with `run_append` and rewrite its result with `ready`, so the run continues from the prepared stack. The compiler theorem and `fold_value` then turn the evaluation inside the match into `h`, which selects the error branch.

```lean -keep
theorem reject (ρ : Env) (e : Expr) (err : EvalError) (h : eval ρ e = .error err)
    (s prepared : Stack) (setup k : List Instr)
    (ready : run ρ setup s = .ok prepared) :
    run ρ (setup ++ (compile (walk cancelPair e) ++ k)) s = .error (.eval err) := by
  rw [run_append, ready]
  change run ρ (compile (walk cancelPair e) ++ k) prepared = _
  rw [compile_correct, fold_value, h]
```

```lean -show
end Chapter06
```
