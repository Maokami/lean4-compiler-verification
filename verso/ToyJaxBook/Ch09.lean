import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Ch08

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Small-Step Machine Semantics" =>
%%%
tag := "ch09"
file := "chapter-09"
%%%

:::chapterGuide
*In this chapter.* Record the machine state before and after an instruction. Prove that a machine has a unique final result and compare it with the interpreter of Chapter 6.

*Prerequisites.* Chapters 3 and 5–8.

*Next.* [Chapter 10](chapter-10/index.html) proves forward and backward simulation between source derivations and small-step machine chains, and joins Chapters 1–9 into one end-to-end compiler theorem.
:::

*Lean 4* · [The Lean file of this chapter](lean/Ch09.html) · [All Lean sources](lean/index.html) · Module `Chapter09` · 5 exercises & homework (`C09-TRACE`–`C09-SCALE`)

:::keyTerms
Term :: Symbol / Lean :: Meaning :: First use
Machine state :: $`σ`, `State` :: Either running configuration `.run code stack` ($`⟨c, s⟩`) or halted error `.fail err` :: §9.2
One machine step :: $`σ \to_ρ σ'`, `MStep` :: Seven-rule small-step relation executing one head instruction in environment $`ρ` :: §9.2
Zero or more steps :: $`σ \to_ρ^* τ`, `MStar` :: Reflexive-transitive closure joining finite chains of `MStep` transitions :: §9.3
Final state :: `Final σ` :: Halted configuration (`⟨[], s⟩` or `fail err`) from which no further step exists :: §9.4
Unique final state :: `MStar.final_unique` :: Determinism corollary forcing any two completed chains from one start to agree :: §9.4
:::

A compiler proof can follow a target machine one instruction at a time. For example, one source addition may require a load, a push, and an add in the target. Chapter 8 establishes that the code generated for a checked expression succeeds. To say where that code is in its execution, we need both the remaining instructions and the stack at that point.

*What can we prove about a machine by describing a single step as a relation?*

We define a relation for one instruction, build finite executions from it, and prove that they agree with the interpreter whenever they finish. The same relation can describe individual steps when a machine is extended with instructions that run forever.

:::figureDiagram "ch09-small-step-chain"
Small-step transitions (`MStep` / `MStar`), deterministic branching to `Final` states, and expressibility of nonterminating `RepeatStep` loops.
:::

:::table +header
*
  * Aspect
  * Recursive list runner (`run`, Ch 6)
  * Small-step machine relation (`MStep` / `MStar`, Ch 9)
*
  * Lean definition
  * Total function `Env → List Instr → Stack → Except VMError Stack`
  * Inductive relations `MStep ρ : State → State → Prop` and `MStar ρ`
*
  * Intermediate states
  * Hidden inside recursive calls; returns only final stack or error
  * First-class `State.run code stack` configurations inspectable at every step
*
  * Nonterminating extensions
  * Rejected by Lean's termination checker if a jump repeats a state
  * Cleanly modeled (`RepeatStep`, §9.6) without fuel or artificial bounds
*
  * Uniqueness of outcome
  * Automatic from being a function
  * Proved via `MStep.deterministic` + `final_no_step` (`MStar.final_unique`)
:::

:::table +header
*
  * Earlier result
  * What we use
  * Lean name
*
  * §3.4–3.5
  * Rule analysis and structural induction connect the evaluation rules to a function.
  * `Evaluates`, `evaluates_iff`
*
  * Theorem 5.3
  * Optimization preserves the value or the first error.
  * `opt_equiv`
*
  * Definitions 6.1–6.2
  * One instruction acts on the stack, and execution consumes a list of instructions.
  * `step`, `run`
*
  * Theorem 7.2
  * Generated code respects the source result on every initial stack.
  * `compile_stack`
*
  * Corollary 8.10
  * Code generated for a checked expression finishes with a matrix of the inferred shape.
  * `compiled_safe`
:::

```lean -show
namespace Chapter09

open Chapter01 (Matrix transpose scaleMatrix)
open Chapter02 (Env EvalError addMatrices)
open Chapter04 (A B D ρA ρD bigE)
open Chapter05 (opt)
open Chapter06 (Instr Stack VMError step run S observeStack ScaleInstr stepScale)
open Chapter07 (compile)
```

# Why describe steps?
%%%
tag := "why-small-steps"
%%%

Run the optimized code for the recurring expression $`E=T(T(x+⟨B⟩))`. Theorem 5.3 lets us expect the same observable result from the optimized expression. In Chapter 7 the compiler emits a load for the name, a push for the literal, and an add for the sum. The optimized expression has no transposes, so the instruction list is exactly $`[\mathrm{load}\ x,\mathrm{push}\ B,\mathrm{add}]`.

Take $`A` and $`B` of shape 2×3, and $`D` of shape 3×1, as in Chapter 6. The environment $`ρ_A` maps $`x` to $`A` and all other names to $`D`. Start with the stack $`[D]`. Load puts $`A` on top, push puts $`B` above $`A`, and add replaces those two matrices with $`S=A+B`. The initial matrix $`D` remains below the sum.

:::table +header
*
  * Instructions executed
  * Remaining code
  * Stack, top first
*
  * 0
  * `[load x, push B, add]`
  * `[D]`
*
  * 1
  * `[push B, add]`
  * `[A, D]`
*
  * 2
  * `[add]`
  * `[B, A, D]`
*
  * 3
  * `[]`
  * `[S, D]`
:::

The function of Definition 6.2 reports $`\mathrm{ok}([S,D])` as a single result. The table gives an additional fact about the execution: there is a state in which the add is still pending and both operands are present. We can stop the trace there, reason about that state, and continue from exactly the same code and stack.

The definition of `run` relies on a strict decrease in the length of the remaining code. If an instruction could jump back to itself, the next state could have the same code and stack. Lean accepts the current recursive definition because the recursive call receives the tail of the original code list. A backward jump removes that reason for termination.

The table also makes the operand order visible. At the start of the third instruction, the stack top holds the right operand and the next entry holds the left operand. Chapter 6 fixes that convention for every use of add. A trace stores enough information to check the convention even when the final result of the operation would look unchanged.

For example, reversing the operands of a successful addition can leave every matrix entry unchanged. In a failed run the two shapes carry different roles. One trace can show us where the operands reached the stack, and an error can show us which shape belonged to each operand. The two observations cover different parts of the check.

A relation records that a next state is permitted. Such a claim can have a finite proof even when we can keep making the same step forever. We develop the relation for the four existing instructions first. This keeps the original programs and lets us compare the two descriptions before changing the instruction set.

# States and seven rules
%%%
tag := "machine-step"
%%%

*Definition 9.1 (Machine state).* A *machine state* is either a pair of remaining code and a stack, written $`⟨c,s⟩`, or a recorded machine error, written $`\mathrm{fail}(d)`. The environment is fixed throughout a run. The code is the suffix still to be executed, so the first instruction in it gives the current position.

The state $`⟨[],s⟩` keeps the successful stack for later inspection. A failure state records only the machine error, just as `run` returns an error without a stack. Therefore an error can distinguish bad operand shapes from too few operands while retaining the distinction between the left and right shapes.

Declare the two state constructors before using them as endpoints of a step.

```lean
inductive State where
  | run (code : List Instr) (stack : Stack)
  | fail (err : VMError)
```

`State.run` carries ordinary code and a stack. `State.fail` carries the same `VMError` that Definition 6.1 uses.

*Definition 9.2 (One step).* The judgment $`σ\to_ρ σ'` means that the machine in state $`σ` can take *one step* to state $`σ'` in $`ρ`. This is a *small-step* description of execution. Its seven rules each consume one instruction or record an error raised by that instruction.

Load looks up the environment and Push takes the literal as given. Both put their matrix above the entire old stack.

$$`\dfrac{}{\langle \mathrm{load}\ x::c,s\rangle\to_ρ\langle c,ρ(x)::s\rangle}\;\textsf{Load}\qquad\dfrac{}{\langle \mathrm{push}\ m::c,s\rangle\to_ρ\langle c,m::s\rangle}\;\textsf{Push}`

Transpose replaces the top matrix by its transpose. When the stack is empty, the same instruction requires one operand and makes an error step.

$$`\dfrac{}{\langle \mathrm{transpose}::c,m::s\rangle\to_ρ\langle c,τ(m)::s\rangle}\;\textsf{Trans}\qquad\dfrac{}{\langle \mathrm{transpose}::c,[]\rangle\to_ρ\mathrm{fail}(\mathrm{stackUnderflow}(1))}\;\textsf{TransUnderflow}`

The next two rules both require two matrices at the top of the stack. The top matrix $`b` is the right operand. The matrix $`a` beneath it is the left operand. The two rules share a source pattern and use the result of the same ordered call to `addMatrices` as their premise.

$$`\dfrac{\mathrm{addMatrices}\ a\ b=\mathrm{ok}(m)}{\langle \mathrm{add}::c,b::a::s\rangle\to_ρ\langle c,m::s\rangle}\;\textsf{AddOk}`

$$`\dfrac{\mathrm{addMatrices}\ a\ b=\mathrm{error}(d)}{\langle \mathrm{add}::c,b::a::s\rangle\to_ρ\mathrm{fail}(\mathrm{eval}(d))}\;\textsf{AddError}`

AddUnderflow applies when the stack has fewer than two entries. It combines the empty and singleton stack cases.

$$`\dfrac{|s|<2}{\langle \mathrm{add}::c,s\rangle\to_ρ\mathrm{fail}(\mathrm{stackUnderflow}(2))}\;\textsf{AddUnderflow}`

Return to the penultimate row of the table in §9.1. Its source state has `add` at the head and `[B, A, D]` on the stack. Since $`A` and $`B` have equal shapes, applying AddOk with the premise below produces the final row. The inference consumes precisely the two operands, so it leaves $`D` untouched.

$$`\dfrac{\mathrm{addMatrices}\ A\ B=\mathrm{ok}(S)}{\langle [\mathrm{add}],[B,A,D]\rangle\to_{ρ_A}\langle [],[S,D]\rangle}\;\textsf{AddOk}`

A rule for a failing instruction counts the attempt as a step. For instance, from a transpose with an empty stack we can reach the underflow error in one step. The source remains a state with a pending instruction, and the destination has the error as its entire content. If we left this rule out, the same source would have no successor and the trace would never record what went wrong.

The rule names also make it possible to classify an observed step. Suppose an add has a destination with remaining code and some stack. Its derivation cannot end in AddError or AddUnderflow because both conclude failure states. Inverting the judgment therefore gives an AddOk premise, including the precise equation for the operation on the two operands.

Give each rule one Lean constructor with the same conclusion and premises.

```lean
inductive MStep (ρ : Env) : State → State → Prop where
  | load (x : String) (c : List Instr) (s : Stack) :
      MStep ρ (.run (.load x :: c) s) (.run c (ρ x :: s))
  | push (m : Matrix) (c : List Instr) (s : Stack) :
      MStep ρ (.run (.push m :: c) s) (.run c (m :: s))
  | trans (c : List Instr) (m : Matrix) (s : Stack) :
      MStep ρ (.run (.transpose :: c) (m :: s)) (.run c (transpose m :: s))
  | transUnderflow (c : List Instr) :
      MStep ρ (.run (.transpose :: c) []) (.fail (.stackUnderflow 1))
  | addOk {c : List Instr} {a b m : Matrix} {s : Stack} :
      addMatrices a b = .ok m →
      MStep ρ (.run (.add :: c) (b :: a :: s)) (.run c (m :: s))
  | addError {c : List Instr} {a b : Matrix} {s : Stack} {d : EvalError} :
      addMatrices a b = .error d →
      MStep ρ (.run (.add :: c) (b :: a :: s)) (.fail (.eval d))
  | addUnderflow {c : List Instr} {s : Stack} :
      s.length < 2 → MStep ρ (.run (.add :: c) s) (.fail (.stackUnderflow 2))
```

`MStep` is a relation on two values of type `State`. Its parameter `ρ` is shared by every constructor. The two states are indices. For example, returning from `addOk` fixes the instruction at the head of the source and fixes both the code and the stack of the target.

# Sequences of steps
%%%
tag := "machine-star"
%%%

A single step tells us where we are after one instruction. To say that the whole optimized program reaches $`⟨[],[S,D]⟩`, we need to connect the three steps. The end of each step must equal the start of the next, including its remaining code and stack. The environment stays fixed across the entire chain.

*Definition 9.3 (Zero or more steps).* The judgment $`σ\to_ρ^*τ` means that $`τ` can be reached from $`σ` by a finite chain of *zero or more steps*. Refl gives the empty chain. Step prepends a single step to a chain whose first state is its destination.

$$`\dfrac{}{σ\to_ρ^*σ}\;\textsf{Refl}\qquad\dfrac{σ\to_ρ υ\quad υ\to_ρ^*τ}{σ\to_ρ^*τ}\;\textsf{Step}`

There are two ways to read a chain. Operationally it lists the states visited during a finite portion of an execution. As a proof, it includes evidence of a valid step between each adjacent pair. A bare list of states would let us put an arbitrary stack between two commands. The constructor demands evidence that the preceding state actually makes that stack available.

Refl can be used at any state, whether or not code remains. Thus the multiple-step judgment by itself does not assert termination. After the load and push in the table we may already end a chain. We obtain a statement about termination only when we also specify that the destination is an endpoint such as empty code or a failure.

The relation is the *reflexive and transitive closure* of the one-step relation. Reflexivity comes from Refl. For transitivity, take a chain to a middle state and a chain from there to the destination. Induct on the first chain. An empty first chain leaves the second chain as the result. For a nonempty first chain, keep its first step and apply the induction hypothesis to the remaining steps and the second chain.

Define the two chain constructors and prove that chains with a common endpoint can be joined.

```lean
inductive MStar (ρ : Env) : State → State → Prop where
  | refl (σ : State) : MStar ρ σ σ
  | step {σ₁ σ₂ σ₃ : State} : MStep ρ σ₁ σ₂ → MStar ρ σ₂ σ₃ → MStar ρ σ₁ σ₃

theorem MStar.trans {ρ : Env} {σ₁ σ₂ σ₃ : State}
    (h₁ : MStar ρ σ₁ σ₂) (h₂ : MStar ρ σ₂ σ₃) : MStar ρ σ₁ σ₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)
```

The relation reuses `ρ` from `MStep` as a parameter of the whole closure. In the induction for `MStar.trans`, the middle endpoint varies with the first derivation. The induction hypothesis therefore takes `h₂` as an argument at the endpoint it has learned from that derivation.

For the run in §9.1, put Refl after the last state. Prepend AddOk, then Push, then Load. Lean builds the same chain with nested uses of `MStar.step`. The goal names the compiled code. The `change` line spells out the reduced instruction list and preserves the initial and final stacks.

```lean
example : MStar ρA (.run (compile (opt bigE)) [D]) (.run [] [S, D]) := by
  change MStar ρA (.run [.load "x", .push B, .add] [D]) (.run [] [S, D])
  exact .step (.load "x" [.push B, .add] [D])
    (.step (.push B [.add] [A, D]) (.step (.addOk rfl) (.refl (.run [] [S, D]))))
```

An error also ends a chain. For a second trace use $`ρ_D`, which gives $`D` to every name, and start with $`[]`. Load gives $`[D]` and Push gives $`[B,D]`. AddError sees the left shape 3×1 and the right shape 2×3, so the third state change records that ordered mismatch.

```lean
example : MStar ρD (.run (compile (opt bigE)) []) (.fail (.eval (.shapeMismatch (3, 1) (2, 3)))) := by
  change MStar ρD (.run [.load "x", .push B, .add] []) (.fail (.eval (.shapeMismatch (3, 1) (2, 3))))
  exact .step (.load "x" [.push B, .add] [])
    (.step (.push B [.add] [D])
      (.step (.addError rfl) (.refl (.fail (.eval (.shapeMismatch (3, 1) (2, 3)))))))
```

In both examples the last `.refl` proves a chain of zero steps. In the error example that endpoint is a failure state. Forming the empty chain there says that the error has already been reached. Nothing in Refl licenses an extra execution step out of that state.

The table follows the nonempty case of `MStar.trans`. It uses the local names shown by Lean after naming the second constructor's premises.

:::table +header
*
  * Point in the proof
  * Available fact
  * Goal
*
  * After `induction h₁` in the step case
  * `ih : MStar ρ σ₃✝ σ₃ → MStar ρ σ₂✝ σ₃` and `h₂ : MStar ρ σ₃✝ σ₃`
  * `⊢ MStar ρ σ₁✝ σ₃`
*
  * After applying the induction hypothesis to `h₂`
  * `tail : MStar ρ σ₂✝ σ₃` and `hs : MStep ρ σ₁✝ σ₂✝`
  * `⊢ MStar ρ σ₁✝ σ₃`
*
  * After prepending `hs`
  * The step constructor combines `hs` and `tail`.
  * Closed
:::

The goal stays the same while the induction hypothesis supplies the missing tail. The new fact is a whole chain, so it fills the second argument of the constructor. The first argument still needs the one-step proof `hs`.

# Determinism and final states
%%%
tag := "final-states"
%%%

The traces show a successful end and a failure end. A prefix ending just before `add` is also a legitimate chain, but another instruction remains. The next definitions distinguish the endpoints that describe a finished execution from any other endpoint of a finite chain.

*Definition 9.4 (Final state).* A *final state* is either $`⟨[],s⟩` for any stack $`s` or $`\mathrm{fail}(d)` for any machine error $`d`. Whether a running state is final depends on its code. In particular an empty stack with a pending transpose is nonfinal, and its next step records underflow.

*Lemma 9.5 (No steps from a final state).* If $`σ` is final, there is no $`τ` with $`σ\to_ρτ`. Inspect the source of each rule. Every source has an instruction at its head. An empty-code state has no head, and a failure state has no code at all.

Implement the test for a final state, then rule out steps from a state that passes it.

```lean
def Final : State → Prop
  | .run [] _ => True
  | .fail _ => True
  | .run (_ :: _) _ => False

theorem final_no_step {ρ : Env} {σ σ' : State} (hf : Final σ) : ¬ MStep ρ σ σ' := by
  intro h
  cases h <;> simp [Final] at hf
```

The proof opens a hypothetical step with `cases h`, the inversion technique introduced in Chapter 3. In every branch the start state now matches the nonempty-code clause of `Final`, making the assumption `hf` false.

:::annotatedFormula
$`(\sigma \to_\rho^* \sigma_1) \;\land\; (\sigma \to_\rho^* \sigma_2) \;\land\; \mathrm{Final}\ \sigma_1 \;\land\; \mathrm{Final}\ \sigma_2 \;\Longrightarrow\; \sigma_1 = \sigma_2`

*No step after halting (`final_no_step`, Lemma 9.5)*: rules out the asymmetric cases where one chain stops at `refl` (already `Final`) while the other takes a `step`.

*Single-step determinism (`MStep.deterministic`, Theorem 9.6)*: forces the two first steps `σ → σ'` and `σ → σ''` of two nonempty chains to land on the exact same next configuration `σ' = σ''`.
:::

*Proof strategy.* Prove `MStep.deterministic` by simultaneous inversion (`cases h₁ <;> cases h₂`): out of 49 constructor pairs, mismatched head instructions vanish immediately, `addOk` vs `addError` clash on `addMatrices a b`, and `addUnderflow` (`s.length < 2`) contradicts a two-operand stack `b :: a :: rest` (`2 ≤ length`). Then prove `MStar.final_unique` by rule induction on the first chain `h₁`, inverting `h₂` at each step: `final_no_step` kills mixed `refl`/`step` pairs, and `MStep.deterministic` aligns both tails at the common successor state.

*Theorem 9.6 (Determinism).* If two one-step derivations have the same starting state in the same environment, their destinations are equal. This proves uniqueness conditional on having a step. C09-STUCK investigates existence for nonfinal states separately.

Inspect the instruction at the shared start. Load and Push have only one rule each. Trans and TransUnderflow cannot compete because their source stacks have different forms. For addition, the two rules with two operands consult one expression, `addMatrices a b`. It cannot equal both a successful and a failed value. Two successful results must contain the same matrix, and two failed results must contain the same error.

A rule with two operands still has to be compared with AddUnderflow. The former exposes a stack of length $`|s|+2`. The latter requires length below 2. Their premises are incompatible for any tail, regardless of the entries or shapes of the matrices.

We have compared rules by the information written in their conclusions and premises. No priority between AddOk and AddError was needed. A rule judgment permits every derivable result, so ordering the constructor declarations would not resolve an overlap. Instead the proof establishes that the overlap of their source patterns is harmless because their premises are mutually exclusive.

It is possible to change a rule so that the proof breaks while many familiar runs still succeed. If AddUnderflow also applied on stacks with exactly two elements, a load followed by a push and an add could have two destinations. A correct sum and an underflow error would both follow from the same state. The length condition prevents this conflict on every two-element stack.

Use case analysis on both derivations and simplify their conclusions and assumptions together.

```lean
theorem MStep.deterministic {ρ : Env} {σ σ₁ σ₂ : State}
    (h₁ : MStep ρ σ σ₁) (h₂ : MStep ρ σ σ₂) : σ₁ = σ₂ := by
  cases h₁ <;> cases h₂ <;> simp_all [Nat.add_assoc, Nat.not_lt.mpr (Nat.le_add_left 2 _)]
```

`simp_all` uses hypotheses when simplifying the target and other hypotheses. Here it handles equal constructors, discrepant instructions, and equalities of `Except` results. The supplied length facts exclude the remaining comparisons with AddUnderflow. `Nat.add_assoc` puts the two additions of 1 together, and the `Nat.not_lt` fact then rules out length below 2.

We can also prove the length fact in isolation using `omega` from §0.8. It sees linear arithmetic after `List.length_cons` exposes each added entry. The theorem above uses an explicit natural-number bound for this subproof.

```lean
example (a b : Matrix) (s : Stack) : ¬ (b :: a :: s).length < 2 := by
  simp only [List.length_cons]
  omega
```

*Corollary 9.9 (Unique final state).* If two finite chains start at the same state in $`ρ` and both end at final states, those final states are equal. This holds for stacks after normal completion and for errors. In particular there cannot be a successful end on one chain and a failure end on the other.

Induct on the first chain and compare it to the second. If both are empty, both end at their shared start. If exactly one chain is empty, its endpoint is already final. The first step of the other chain contradicts Lemma 9.5.

If both chains begin with a step, Theorem 9.6 identifies the two successor states. Rewrite the second tail to start at the successor of the first chain and apply the induction hypothesis. The revised tails meet the same finality hypotheses as the original chains because only their starts changed.

Prove both empty-chain cases and the two-step comparison in Lean.

```lean
theorem MStar.final_unique {ρ : Env} {σ σ₁ σ₂ : State}
    (h₁ : MStar ρ σ σ₁) (h₂ : MStar ρ σ σ₂) (f₁ : Final σ₁) (f₂ : Final σ₂) :
    σ₁ = σ₂ := by
  induction h₁ with
  | refl =>
    cases h₂ with
    | refl => rfl
    | step hs _ => exact absurd hs (final_no_step f₁)
  | step hs _ ih =>
    cases h₂ with
    | refl => exact absurd hs (final_no_step f₂)
    | step hs' rest => exact ih (MStep.deterministic hs' hs ▸ rest) f₁
```

`absurd` closes a goal from a proof of a proposition and a proof of its negation. Here the two proofs are a step out of the final start and the negation given by `final_no_step`. In the last branch, the transport `▸` uses equality of the successors to align the starts of the two tails.

# Agreement with the interpreter
%%%
tag := "machine-run"
%%%

We gave the machine rules using the same operations as Chapter 6. Agreement still requires a theorem. A mistaken AddError could discard the error's operand order while keeping the relation deterministic. The next two results establish the exact connection, first for one instruction and then for any code list.

*Theorem 9.7 (One step and the function).* From $`⟨i::c,s⟩`, the relation reaches $`σ` exactly when the result of `step ρ i s` describes $`σ`. On success with stack $`t`, the state must be $`⟨c,t⟩`. On error with $`d`, it must be $`\mathrm{fail}(d)`.

The proof follows the pattern of §3.4–3.5. In one direction, analyze a rule derivation and show that the function takes its corresponding clause. In the other direction, split on the instruction and the stack to select the constructor for the function result. The tail of the remaining code is unchanged in all successful cases.

Consider the AddOk branch of the first direction. The constructor gives an equation for `addMatrices a b`. Rewriting by the equation makes `step` return the sum on the tail of the stack. In the converse, after finding two operands, split on that same equation's result to choose AddOk or AddError. The split on the shape of the stack handles underflow before either rule is considered.

Prove both directions with the same seven cases of Definition 9.2.

```lean
theorem mstep_iff_step {ρ : Env} {i : Instr} {c : List Instr} {s : Stack} {σ : State} :
    MStep ρ (.run (i :: c) s) σ ↔
      match step ρ i s with
      | .ok s' => σ = .run c s'
      | .error err => σ = .fail err := by
  constructor
  · intro h
    cases h with
    | load | push | trans | transUnderflow => rfl
    | addOk h | addError h =>
      simp only [step, h]
      rfl
    | addUnderflow short =>
      cases s with
      | nil => rfl
      | cons a rest =>
        cases rest with
        | nil => rfl
        | cons b tail =>
          have enough : 2 ≤ (a :: b :: tail).length :=
            Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le tail.length))
          exact absurd short (Nat.not_lt_of_ge enough)
  · intro h
    cases i with
    | load x =>
      change σ = .run c (ρ x :: s) at h
      subst σ
      exact .load x c s
    | push m =>
      change σ = .run c (m :: s) at h
      subst σ
      exact .push m c s
    | transpose =>
      cases s with
      | nil =>
        change σ = .fail (.stackUnderflow 1) at h
        subst σ
        exact .transUnderflow c
      | cons m rest =>
        change σ = .run c (transpose m :: rest) at h
        subst σ
        exact .trans c m rest
    | add =>
      cases s with
      | nil =>
        change σ = .fail (.stackUnderflow 2) at h
        subst σ
        exact .addUnderflow (Nat.zero_lt_succ 1)
      | cons b rest =>
        cases rest with
        | nil =>
          change σ = .fail (.stackUnderflow 2) at h
          subst σ
          exact .addUnderflow (Nat.lt_succ_self 1)
        | cons a tail =>
          cases ha : addMatrices a b with
          | ok m =>
            simp only [step, ha] at h
            change σ = .run c (m :: tail) at h
            subst σ
            exact .addOk ha
          | error err =>
            simp only [step, ha] at h
            change σ = .fail (.eval err) at h
            subst σ
            exact .addError ha
```

The two directions enter the same cases in different ways. The first gets operands and premises from the derivation. The second obtains them from the instruction, the stack and the equation for `addMatrices`. As in Chapter 3, inversion recovers information already implicit in the type of the derivation.

*Theorem 9.8 (Finite execution and the function).* For any code $`c`, initial stack $`s` and environment $`ρ`, the function's successful result is equivalent to a chain to the corresponding empty-code state. Its error result is equivalent to a chain to the corresponding failure state.

$$`\begin{aligned}\mathrm{run}\ ρ\ c\ s=\mathrm{ok}(t)&\iff\langle c,s\rangle\to_ρ^*\langle [],t\rangle,\\ \mathrm{run}\ ρ\ c\ s=\mathrm{error}(d)&\iff\langle c,s\rangle\to_ρ^*\mathrm{fail}(d).\end{aligned}`

For the first direction in each equivalence, follow the computation of `run` by induction on the code list. Keep the starting stack arbitrary so that the induction hypothesis can start on the stack produced by a successful instruction. The empty list reaches its own state. For a nonempty list, Theorem 9.7 supplies the first step from the result of the instruction.

If the instruction succeeds, prepend that step to the chain given by the induction hypothesis. If it fails, use the error step and an empty tail at the failure state. Although the remaining list may have more instructions, no remaining instruction runs after the error.

Prove the two forward directions together by reaching the state obtained by matching on `run`.

```lean
private theorem run_reaches (ρ : Env) (c : List Instr) (s : Stack) :
    MStar ρ (.run c s) (match run ρ c s with
      | .ok s' => .run [] s'
      | .error err => .fail err) := by
  induction c generalizing s with
  | nil => exact .refl (.run [] s)
  | cons i rest ih =>
    cases hs : step ρ i s with
    | ok next =>
      have h : MStep ρ (.run (i :: rest) s) (.run rest next) :=
        mstep_iff_step.mpr (by rw [hs])
      rw [run, hs]
      exact .step h (ih next)
    | error err =>
      have h : MStep ρ (.run (i :: rest) s) (.fail err) :=
        mstep_iff_step.mpr (by rw [hs])
      rw [run, hs]
      exact .step h (.refl (.fail err))
```

The helper builds one chain ending where `run` says it ends. The `ok` case rewrites the computation to the recursive call with the new stack. The `error` case rewrites the computation to an error, so Refl can close the chain immediately.

The code tail and the new stack play separate roles in this induction. The tail decreases structurally and makes the induction valid. The new stack may grow, shrink, or have its top replaced. An induction that fixed the starting stack would give no usable hypothesis after a load with that stack, because the tail runs with one more matrix.

A failure needs no recursive hypothesis. It targets the failure state even if the original code had a long tail. This explains why Theorem 9.8 compares errors by payload rather than by where they arise. The relation gives the location as the source of an error step, whereas the function promises the same resulting error value.

For each converse, a chain already ends at the final state in the statement. The helper gives a second chain from the same source to the state obtained by evaluating `run`. Both endpoints satisfy Definition 9.4, so Corollary 9.9 equates them. Equal final states have the same constructor and the same stack or error. Distinct constructors give an impossible equality.

Specialize the helper for both outcomes and use final uniqueness for each converse.

```lean
theorem run_ok_iff {ρ : Env} {c : List Instr} {s s' : Stack} :
    run ρ c s = .ok s' ↔ MStar ρ (.run c s) (.run [] s') := by
  have reaches := run_reaches ρ c s
  constructor
  · intro h
    simpa [h] using reaches
  · intro h
    cases hr : run ρ c s with
    | ok result =>
      rw [hr] at reaches
      have same := MStar.final_unique reaches h trivial trivial
      cases same
      rfl
    | error err =>
      rw [hr] at reaches
      have same := MStar.final_unique reaches h trivial trivial
      cases same

theorem run_error_iff {ρ : Env} {c : List Instr} {s : Stack} {err : VMError} :
    run ρ c s = .error err ↔ MStar ρ (.run c s) (.fail err) := by
  have reaches := run_reaches ρ c s
  constructor
  · intro h
    simpa [h] using reaches
  · intro h
    cases hr : run ρ c s with
    | ok result =>
      rw [hr] at reaches
      have same := MStar.final_unique reaches h trivial trivial
      cases same
    | error reason =>
      rw [hr] at reaches
      have same := MStar.final_unique reaches h trivial trivial
      cases same
      rfl
```

When `run` returns a stack and the supplied chain also reaches an empty-code state, `cases same` identifies the stacks. When `run` returns an error and the supplied chain reaches an empty-code state, the same tactic eliminates the impossible equality. The error equivalence uses the two constructor cases in the opposite order.

For the optimized expression under $`ρ_A`, the computed final stack has two matrices. The first has shape 2×3 and rows $`[-1,0,1]` and $`[2,3,4]`. The untouched $`D` has shape 3×1 and column entries 2, 1, 0. Under $`ρ_D`, the computation reports the two incompatible shapes in the order recorded in §9.3.

Evaluate the two runs with the exact starting stacks used in §9.3.

```lean (name := ch09Runs)
#eval observeStack (run ρA (compile (opt bigE)) [D])
#eval observeStack (run ρD (compile (opt bigE)) [])
```

```leanOutput ch09Runs
Chapter06.Observation.ok [((2, 3), [[-1, 0, 1], [2, 3, 4]]), ((3, 1), [[2], [1], [0]])]
```

```leanOutput ch09Runs
Chapter06.Observation.error (Chapter06.VMError.eval (Chapter02.EvalError.shapeMismatch (3, 1) (2, 3)))
```

Theorem 7.2 starts from the source result and gives a `run` equality for generated code. Theorem 9.8 turns that equality into a chain. If we also have the premises of Corollary 8.10, the outcome is an empty-code state with a matrix of the inferred shape on top. Those results give the endpoint; the rules let us inspect intermediate states too.

Trace those intermediate machine states on the compound expression $`e_{\star}=⟨B⟩+T(T(x+⟨B⟩))` from §8.6, where $`\mathrm{opt}(e_{\star})=⟨B⟩+(x+⟨B⟩)` compiles to 5 *instructions* and runs before the caller's *continuation* $`k=[\mathrm{transpose}]` on *initial stack* $`[D]` in $`ρ_A`. Watching all 6 small steps reveals how nested subexpressions share one flat *stack* without overwriting live values: step 1 leaves the outer left matrix $`B` on top of $`[D]`, steps 2–4 evaluate the inner sum $`x+⟨B⟩` above that frozen two-matrix frame $`[B,D]` (peaking at depth 4 in $`[B,A,B,D]`), step 5 collapses $`[S,B,D]` to $`[B+S,D]` right at the boundary of $`k`, and step 6 executes the caller's `transpose` to finish at $`⟨[],[τ(B+S),D]⟩`.

:::table +header
*
  * Step and rule
  * Remaining code
  * Stack, top first
  * Active subexpression and frame invariant
*
  * 0 (start)
  * `[push B, load x, push B, add, add, transpose]`
  * $`[D]`
  * Start `G(⟨B⟩)` on caller stack $`s_0=[D]`
*
  * 1 (`Push`)
  * `[load x, push B, add, add, transpose]`
  * $`[B,D]`
  * `G(⟨B⟩)` done; start `G(x+⟨B⟩)` on deeper stack $`s_1=[B,D]`
*
  * 2 (`Load`)
  * `[push B, add, add, transpose]`
  * $`[A,B,D]`
  * `G(x)` done; start inner `G(⟨B⟩)` on $`s_2=[A,B,D]`
*
  * 3 (`Push`)
  * `[add, add, transpose]`
  * $`[B,A,B,D]`
  * Both inner operands ready above frozen $`[B,D]` (peak depth 4)
*
  * 4 (`AddOk`)
  * `[add, transpose]`
  * $`[S,B,D]`
  * `G(x+⟨B⟩)` done ($`S=A+B`); $`s_1=[B,D]` restored below $`S`
*
  * 5 (`AddOk`)
  * `[transpose]`
  * $`[B+S,D]`
  * `G(opt e_star)` done; $`s_0=[D]` restored before continuation `k`
*
  * 6 (`Trans`)
  * `[]`
  * $`[τ(B+S),D]`
  * Caller continuation finishes at `Final` state ($`3\times 2` above $`3\times 1`)
:::

```lean -keep
def sumBS : Matrix := ⟨2, 3, fun i j => B.entry i j + S.entry i j⟩

example : compile (opt (.add (.lit B) bigE)) ++ [.transpose] =
    [.push B, .load "x", .push B, .add, .add, .transpose] := rfl

example : MStar ρA
    (.run (compile (opt (.add (.lit B) bigE)) ++ [.transpose]) [D])
    (.run [] [transpose sumBS, D]) := by
  change MStar ρA
    (.run [.push B, .load "x", .push B, .add, .add, .transpose] [D])
    (.run [] [transpose sumBS, D])
  exact .step (.push B [.load "x", .push B, .add, .add, .transpose] [D])
    (.step (.load "x" [.push B, .add, .add, .transpose] [B, D])
      (.step (.push B [.add, .add, .transpose] [A, B, D])
        (.step (.addOk (m := S) rfl)
          (.step (.addOk (m := sumBS) rfl)
            (.step (.trans [] sumBS [D])
              (.refl (.run [] [transpose sumBS, D])))))))
```

# Going further
%%%
tag := "ch09-going-further"
%%%

## A repeat instruction
%%%
tag := "repeat-instruction"
%%%

Extend the machine with one distinguished instruction, Repeat. When it is about to execute Repeat, it retains its stack and returns to the same instruction. In a real machine a jump would refer to a location in a stored program. Here one instruction jumping to its own location suffices to demonstrate the problem.

$$`\dfrac{}{\langle \mathrm{repeat},s\rangle\to_ρ\langle \mathrm{repeat},s\rangle}\;\textsf{Repeat}`

For the stack $`[D]`, this rule gives the same state after one step and after two steps. We can keep applying it for any finite number of steps. Every endpoint of these finite prefixes still has Repeat pending. In particular, a return to the original state gives no evidence that the machine has finished.

Keep the existing state and step as the base cases of the extension and prove two individual Repeat steps.

```lean -keep
inductive RepeatState where
  | base (σ : State)
  | repeat (s : Stack)

inductive RepeatStep (ρ : Env) : RepeatState → RepeatState → Prop where
  | base {σ τ : State} : MStep ρ σ τ → RepeatStep ρ (.base σ) (.base τ)
  | again (s : Stack) : RepeatStep ρ (.repeat s) (.repeat s)

example : RepeatStep ρA (.repeat [D]) (.repeat [D]) ∧
    RepeatStep ρA (.repeat [D]) (.repeat [D]) :=
  ⟨.again [D], .again [D]⟩
```

Each use of `again` is a complete derivation regardless of how many steps follow it. The pair gives a finite prefix of length two. Its two components are both valid even though the extended machine never reaches a final base state from `.repeat [D]`.

## What a total execution function can report
%%%
tag := "repeat-and-termination"
%%%

The current result type offers only a final stack or a machine error. For Repeat, neither outcome is justified. An attempted definition that calls itself on exactly the same state fails Lean's termination check. There is no smaller remaining list on that transition, and choosing a new measure cannot make a state strictly smaller than itself.

A total evaluator with an explicit bound can report an unfinished execution when the bound is reached. Such a report records how far the bounded evaluation went. It does not imply that the original machine can never finish: a run that needs three steps also remains unfinished under a bound of two. One-step rules have no such bound in their statement.

An arbitrary bound can reproduce one of the finite prefixes of the repeat execution. With bound one it reports the original state after one step, and with bound two it reports the same state after two. The agreement between those reports does not prove that all bounded evaluations have finished. An explicit loop invariant explains the coincidence: every Repeat transition preserves both the instruction and the stack.

The original machine's length argument has no matching invariant for a completed Repeat run. One can still prove local properties of every repeated step by inverting its rule. For example, all states reached this way have the same stack. This is a property of each finite portion of execution even when a final result is unavailable.

Finite chains also permit a distinction between termination and progress. In the original machine a nonfinal state has a step and the code becomes shorter on every successful instruction. In the extension Repeat always has a step, but the relation keeps the same pending instruction forever. A theorem about eventual arrival at a final state needs a separate argument.

# Summary
%%%
tag := "ch09-summary"
number := false
%%%

:::table +header
*
  * Number
  * Statement
  * Lean name
*
  * Definition 9.1
  * A state keeps code and a stack, or a machine error.
  * `State`
*
  * Definition 9.2
  * Seven rules for one machine step.
  * `MStep`
*
  * Definition 9.3
  * Finite chains, including an empty chain, and their composition.
  * `MStar`, `MStar.trans`
*
  * Definition 9.4
  * Empty code and failures are final.
  * `Final`
*
  * Lemma 9.5
  * A final state has no step.
  * `final_no_step`
*
  * Theorem 9.6
  * One start determines at most one next state.
  * `MStep.deterministic`
*
  * Theorem 9.7
  * One step agrees with the result of the instruction function.
  * `mstep_iff_step`
*
  * Theorem 9.8
  * Chains to successful and failed endpoints agree with the interpreter.
  * `run_ok_iff`, `run_error_iff`
*
  * Corollary 9.9
  * Final endpoints of chains from one start agree.
  * `MStar.final_unique`
:::

:::table +header
*
  * Lean construct
  * Use
  * First used
*
  * Inductive type for two kinds of state
  * Use a constructor for code and a stack and a constructor for a machine error.
  * §9.2 (`inductive` in Chapter 0)
*
  * Reflexive and transitive closure with a parameter
  * Keep the same environment in the single step and the tail.
  * §9.3
*
  * `simp_all`
  * Simplify hypotheses and goals together after inverting step derivations.
  * §9.4
*
  * `absurd`
  * Close a branch with a step and a proof that it cannot exist.
  * Used in C03-DET, explained in §9.4
*
  * `List.length` with `omega`
  * Exclude underflow when two operands are present.
  * §9.4 (arithmetic tactic in §0.8, stack lengths in C06-DEPTH (§6.6.3))
:::

::::proofExercise "Board exercise — Why changing s.length < 2 to s.length ≤ 2 in AddUnderflow breaks determinism"
Suppose a machine designer writes `s.length ≤ 2` instead of `s.length < 2` in the premise of `MStep.addUnderflow`. Exhibit a single reachable configuration `σ` of `compile (opt bigE)` in `ρ_A` on initial stack `[]` that now steps to *two distinct* `Final` states, and state which downstream theorem in Chapter 10 would collapse as a consequence.

1. Running `[.load "x", .push B, .add]` on `[]` in `ρ_A` reaches `σ = .run [.add] [B, A]` after two steps, where the stack `[B, A]` has length `2`.
2. Because `addMatrices A B = .ok S`, rule `addOk` steps `σ` to the normal final state `.run [] [S]`. At the same time, because `[B, A].length = 2 ≤ 2`, the buggy `addUnderflow` rule *also* steps `σ` to the failure final state `.fail (.stackUnderflow 2)`!
3. Both `.run [] [S]` and `.fail (.stackUnderflow 2)` satisfy `Final`, refuting `MStep.deterministic` and `MStar.final_unique` — which in turn breaks Chapter 10's `backward` simulation proof!
::::

# Further reading
%%%
tag := "ch09-further"
number := false
%%%

* Tobias Nipkow and Gerwin Klein, [_Concrete Semantics with Isabelle/HOL_](https://concrete-semantics.org/), Springer, 2014, Chapters 7–8. Small-step semantics for commands and compiler correctness.
* Anne Baanen, Alexander Bentkamp, Jasmin Blanchette, Xavier Généreux, Johannes Hölzl and Jannis Limperg, [_The Hitchhiker's Guide to Logical Verification_](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf), 2026 Desktop Edition, Chapter 9. Small-step and big-step semantics for an imperative language.

# Exercises
%%%
tag := "ch09-exercises"
number := false
%%%

The exercises use the optimized code of §9.1, the final-state test of §9.4, and the addition cases of determinism. The table collects the starting files and check commands.

:::table +header
*
  * ID
  * Starter
  * Check command
*
  * C09-TRACE
  * `exercises/09/C09-TRACE.lean`
  * `python3 check_exercise.py C09-TRACE MyC09Trace.lean`
*
  * C09-STUCK
  * `exercises/09/C09-STUCK.lean`
  * `python3 check_exercise.py C09-STUCK MyC09Stuck.lean`
*
  * C09-DET
  * `exercises/09/C09-DET.lean`
  * `python3 check_exercise.py C09-DET MyC09Det.lean`
:::

## C09-TRACE · A step chain ★
%%%
tag := "C09-TRACE"
%%%

Run the optimized code of $`E` under $`ρ_A` with an empty stack. Write the three step judgments on paper and then prove `traceFolded` with constructors of `MStar`. Compare the trace to §9.3, where another matrix was present initially.

```
cp -n exercises/09/C09-TRACE.lean MyC09Trace.lean
python3 check_exercise.py C09-TRACE MyC09Trace.lean
```

Hint: Use Load, Push and AddOk in that order, with an empty chain at the end.

[Solution ↓](chapter-09/index.html#sol-C09-TRACE)

## C09-STUCK · Does every nonfinal state step? ★
%%%
tag := "C09-STUCK"
%%%

Prove `nonfinalSteps`. For a nonfinal state there is some next state. In particular a pending transpose with no matrix on the stack has an error step.

```
cp -n exercises/09/C09-STUCK.lean MyC09Stuck.lean
python3 check_exercise.py C09-STUCK MyC09Stuck.lean
```

Hint: Use the nonfinal hypothesis to exclude failure and empty code. For nonempty code use the two outcomes of Theorem 9.7.

[Solution ↓](chapter-09/index.html#sol-C09-STUCK)

## C09-DET · The addition case of determinism ★★
%%%
tag := "C09-DET"
%%%

Prove `addNextUnique` directly from the rules. The code starts with add and the stack has two operands followed by an arbitrary tail. An equation says the ordered addition succeeds. Show that any step from this state agrees with that equation.

```
cp -n exercises/09/C09-DET.lean MyC09Det.lean
python3 check_exercise.py C09-DET MyC09Det.lean
```

Hint: Invert the derivation. The length bound excludes AddUnderflow, and the given equation distinguishes AddOk and AddError.

[Solution ↓](chapter-09/index.html#sol-C09-DET)

# Homework
%%%
tag := "ch09-homework"
number := false
%%%

C09-RUN isolates the success direction of Theorem 9.8. C09-SCALE continues the scalar-multiplication thread with the extra instruction from Chapter 6.

:::table +header
*
  * ID
  * Starter
  * Check command
*
  * C09-RUN
  * `exercises/09/C09-RUN.lean`
  * `python3 check_exercise.py C09-RUN MyC09Run.lean`
*
  * C09-SCALE
  * `exercises/09/C09-SCALE.lean`
  * `python3 check_exercise.py C09-SCALE MyC09Scale.lean`
:::

## C09-RUN · From a successful run to a chain ★★★
%%%
tag := "C09-RUN"
%%%

Prove `successfulRunSteps` by induction on the remaining code. The premise is a successful result of the interpreter, and the conclusion is a chain to the corresponding empty-code state. Derive this implication using Theorem 9.7 and the definition of `run`.

```
cp -n exercises/09/C09-RUN.lean MyC09Run.lean
python3 check_exercise.py C09-RUN MyC09Run.lean
```

Hint: Keep the initial stack arbitrary. A successful first instruction changes the stack to which you apply the induction hypothesis.

[Solution ↓](chapter-09/index.html#sol-C09-RUN)

## C09-SCALE · One step for multiplication by a scalar ★★
%%%
tag := "C09-SCALE"
%%%

Use the extended instruction type from [C06-SCALE](chapter-06/index.html#C06-SCALE). The state now stores extended instructions, and the base rules reuse ordinary one-step derivations. Prove `scaleStepIff`, the analogue of Theorem 9.7 restricted to a scale at the head of the code. Check by hand the factor 0 with an empty stack and with two matrices.

```
cp -n exercises/09/C09-SCALE.lean MyC09Scale.lean
python3 check_exercise.py C09-SCALE MyC09Scale.lean
```

Hint: Use the empty and nonempty stack patterns of `stepScale`. A factor of zero still needs an operand.

[Solution ↓](chapter-09/index.html#sol-C09-SCALE)

# Solutions
%%%
tag := "ch09-solutions"
number := false
%%%

Each code block goes after the imports and opens of its corresponding starting file.

## C09-TRACE
%%%
tag := "sol-C09-TRACE"
%%%

The changing stacks are $`[]`, $`[A]`, $`[B,A]` and $`[S]`. Each cons step removes one instruction. The final state has no matrix below $`S` because the starting stack was empty.

```lean -keep
open Chapter04 (ρA bigE)
open Chapter05 (opt)
open Chapter06 (S)
open Chapter07 (compile)
open Chapter09 (MStar)

theorem traceFolded : MStar ρA (.run (compile (opt bigE)) []) (.run [] [S]) := by
  change MStar ρA (.run [.load "x", .push Chapter04.B, .add] []) (.run [] [S])
  exact .step (.load "x" [.push Chapter04.B, .add] [])
    (.step (.push Chapter04.B [.add] [Chapter04.A])
      (.step (.addOk rfl) (.refl (.run [] [S]))))
```

## C09-STUCK
%%%
tag := "sol-C09-STUCK"
%%%

A nonfinal state has a head instruction. Its function result is either a new stack or an error. Each of those outcomes gives a witness for the existential claim.

```lean -keep
open Chapter09 (State MStep Final)

theorem nonfinalSteps {ρ : Chapter02.Env} {σ : State} (h : ¬ Final σ) :
    ∃ σ', MStep ρ σ σ' := by
  cases σ with
  | fail err => exact absurd trivial h
  | run code s =>
    cases code with
    | nil => exact absurd trivial h
    | cons i rest =>
      cases hs : Chapter06.step ρ i s with
      | ok next => exact ⟨.run rest next, Chapter09.mstep_iff_step.mpr (by rw [hs])⟩
      | error err => exact ⟨.fail err, Chapter09.mstep_iff_step.mpr (by rw [hs])⟩
```

## C09-DET
%%%
tag := "sol-C09-DET"
%%%

Two successful results of the same call give the same matrix. An error contradicts the success equation. The underflow premise would require a stack of length $`|s|+2` to have fewer than two elements.

```lean -keep
open Chapter01 (Matrix)
open Chapter02 (Env addMatrices)
open Chapter06 (Instr Stack)
open Chapter09 (State MStep)

theorem addNextUnique {ρ : Env} {c : List Instr} {a b m : Matrix} {s : Stack}
    {σ : State} (hs : MStep ρ (.run (.add :: c) (b :: a :: s)) σ)
    (ha : addMatrices a b = .ok m) : σ = .run c (m :: s) := by
  cases hs with
  | addOk other => rw [ha] at other; cases other; rfl
  | addError other => rw [ha] at other; cases other
  | addUnderflow short =>
    simp only [List.length_cons] at short
    omega
```

## C09-RUN
%%%
tag := "sol-C09-RUN"
%%%

An empty code list returns the original stack, which supplies an empty chain. For a nonempty list, the error case contradicts the success premise. In the successful step case use the induction hypothesis on the resulting stack and prepend the single step.

```lean -keep
open Chapter02 (Env)
open Chapter06 (Instr Stack run)
open Chapter09 (MStar)

theorem successfulRunSteps (ρ : Env) (c : List Instr) (s t : Stack)
    (h : run ρ c s = .ok t) : MStar ρ (.run c s) (.run [] t) := by
  induction c generalizing s with
  | nil =>
    cases h
    exact .refl (.run [] t)
  | cons i rest ih =>
    rw [run] at h
    cases hs : Chapter06.step ρ i s with
    | ok next =>
      rw [hs] at h
      exact .step (Chapter09.mstep_iff_step.mpr (by rw [hs])) (ih next h)
    | error err =>
      rw [hs] at h
      cases h
```

## C09-SCALE
%%%
tag := "sol-C09-SCALE"
%%%

With two matrices the zero factor replaces just the first matrix with its zero multiple, keeping its shape. With an empty stack the instruction gives underflow 1. Elimination of a given step leaves only the scale rules because the head instruction is fixed.

```lean -keep
open Chapter01 (Matrix scaleMatrix)
open Chapter02 (Env)
open Chapter06 (ScaleInstr Stack VMError stepScale)

inductive ScaleState where
  | run (code : List ScaleInstr) (stack : Stack)
  | fail (err : VMError)

inductive ScaleStep (ρ : Env) : ScaleState → ScaleState → Prop where
  | baseOk {i : Chapter06.Instr} {c : List ScaleInstr} {s t : Stack} :
      Chapter09.MStep ρ (.run [i] s) (.run [] t) →
      ScaleStep ρ (.run (.base i :: c) s) (.run c t)
  | baseError {i : Chapter06.Instr} {c : List ScaleInstr} {s : Stack} {err : VMError} :
      Chapter09.MStep ρ (.run [i] s) (.fail err) →
      ScaleStep ρ (.run (.base i :: c) s) (.fail err)
  | scale (a : Int) (c : List ScaleInstr) (m : Matrix) (s : Stack) :
      ScaleStep ρ (.run (.scale a :: c) (m :: s)) (.run c (scaleMatrix a m :: s))
  | scaleUnderflow (a : Int) (c : List ScaleInstr) :
      ScaleStep ρ (.run (.scale a :: c) []) (.fail (.stackUnderflow 1))

theorem scaleStepIff {ρ : Env} {a : Int} {c : List ScaleInstr} {s : Stack} {σ : ScaleState} :
    ScaleStep ρ (.run (.scale a :: c) s) σ ↔
      match stepScale ρ (.scale a) s with
      | .ok t => σ = .run c t
      | .error err => σ = .fail err := by
  constructor
  · intro h
    cases h <;> rfl
  · intro h
    cases s with
    | nil =>
      change σ = .fail (.stackUnderflow 1) at h
      subst σ
      exact .scaleUnderflow a c
    | cons m rest =>
      change σ = .run c (scaleMatrix a m :: rest) at h
      subst σ
      exact .scale a c m rest
```

```lean -show
end Chapter09
```
