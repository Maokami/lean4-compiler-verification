import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Ch09

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Forward and Backward Simulation, and the Chain of Theorems" =>
%%%
tag := "ch10"
file := "chapter-10"
%%%

:::chapterGuide
*In this chapter.* Match each source result to a machine state and prove forward simulation from source derivations to machine step chains. Derive backward simulation from machine determinism and join the results of Chapters 1–9 into one end-to-end compiler theorem.

*Prerequisites.* Chapters 3, 5 and 7–9.

*Next.* This is the final chapter. C10-SCALE finishes the scalar-multiplication thread, and the [Lean sources](lean/index.html) and [Glossary](glossary/index.html) collect every definition and theorem of the book.
:::

*Lean 4* · [The Lean file of this chapter](lean/Ch10.html) · [All Lean sources](lean/index.html) · Module `Chapter10` · 5 exercises & homework (`C10-DIAGRAM`–`C10-SCALE`)

:::keyTerms
Term :: Symbol / Lean :: Meaning :: First use
Correspondence :: `Matches k s R σ` :: Right-edge relation pairing `.ok m` with `⟨k, m :: s⟩` and `.error d` with `fail (eval d)` :: §10.1
Forward simulation :: `forward` :: Every big-step derivation $`ρ ⊢ e ⇓ R` yields a matching `MStar` chain for any `k` and `s` :: §10.2
Backward simulation :: `backward` :: Every completed `MStar` chain of `compile e` to a `Final` state reflects a valid `Evaluates` derivation :: §10.3
Theorem chain :: `pipeline` :: End-to-end guarantee joining `Fits`, `HasShape`, `opt`, `compile`, and `MStar` :: §10.4
:::

A verified compiler rarely connects source programs to machine instructions in one jump. Instead, it relates one step or one completed source evaluation to a finite sequence of target steps, and then reverses that relation so any completed machine run reflects a valid source outcome. Chapter 8 guaranteed that shape-checked expressions evaluate without error, and Chapter 9 turned stack-machine execution into a deterministic small-step relation.

*How do forward and backward simulation connect source derivations to small-step machine chains, and what does the completed chain of theorems guarantee?*

We define the correspondence between source results and machine states, prove forward simulation by rule induction, derive backward simulation from machine determinism, and assemble one theorem that connects shape checking, optimization, code generation and small-step execution.

:::figureDiagram "ch10-simulation-pipeline"
Interactive simulation diagram connecting `Evaluates`, `compile e ++ k`, `MStar`, `Matches k s R σ`, backward simulation from determinism, the `FlipStep` counterexample, and Theorem 10.5 (`pipeline`).
:::

:::table +header
*
  * Aspect
  * Forward simulation (`forward`, Thm 10.2)
  * Backward simulation (`backward`, Thm 10.3)
*
  * Starting assumption
  * Source big-step derivation `Evaluates ρ e R`
  * Completed target execution `MStar ρ (.run (compile e) s) σ` with `Final σ`
*
  * Existential witness produced
  * Target state `σ` reachable via `MStar` satisfying `Matches k s R σ`
  * Source result `R` with `Evaluates ρ e R` and `Matches [] s R σ`
*
  * Continuation parameter `k`
  * Arbitrary `k : List Instr` (essential for compositional subexpression induction!)
  * Empty continuation `k = []` (isolates `compile e` so `σ` is `Final`)
*
  * Proof engine
  * Rule induction on `Evaluates` (`induction h generalizing k s`)
  * `eval_has_derivation` + `forward` (`k = []`) + `MStar.final_unique` (broken by nondeterministic `FlipStep`!)
:::

:::table +header
*
  * Earlier result
  * What we use
  * Lean name
*
  * §3.4–3.5
  * Rule induction over evaluation derivations and total existence of a derivation for `eval`.
  * `Evaluates`, `eval_has_derivation`
*
  * Theorem 5.3
  * Optimization keeps the value or the first error of every expression.
  * `opt_equiv`
*
  * Definition 7.1
  * Translation of expressions into stack-machine instruction lists.
  * `compile`
*
  * Theorems 8.6 and 8.9
  * Shape-checked expressions evaluate without error, and optimization keeps their shape.
  * `safety`, `opt_hasShape`
*
  * Definitions 9.1–9.4 and Corollary 9.9
  * Small-step machine chains, final states and uniqueness of final endpoints.
  * `State`, `MStar`, `Final`, `MStar.final_unique`
:::

```lean -show
namespace Chapter10

open Chapter01 (Matrix shape transpose scaleMatrix)
open Chapter02 (Expr Env EvalError Result sumMatrix eval addMatrices_ok
  addMatrices_mismatch S dDB SExpr)
open Chapter03 (Evaluates eval_has_derivation example_ok example_error SEvaluates)
open Chapter04 (A D ρA ρD bigE)
open Chapter05 (opt opt_equiv)
open Chapter06 (Instr Stack VMError ScaleInstr run observeStack)
open Chapter07 (compile)
open Chapter08 (Shape ShapeEnv Fits HasShape fitsA bigE_shape safety opt_hasShape)
open Chapter09 (State MStep MStar Final)
```

# The simulation diagram: one source result, many machine steps
%%%
tag := "simulation-diagram"
%%%

Chapter 7 proved compiler correctness as an equation between two functions, `eval` and `run`. That style worked because our language terminates and every instruction is deterministic. Chapter 9 replaced `run` with the small-step relation `MStar`, which exposes intermediate states and scales to machines with loops. Now we want to state compiler correctness directly between the source derivation relation `Evaluates` of Chapter 3 and the small-step chain `MStar` of Chapter 9.

Consider our recurring expression $`E=T(T(x+⟨B⟩))` from Definition 7.1, without optimization yet. Its compiled code has five instructions:

$$`G(E)=[\mathrm{load}\ x,\ \mathrm{push}\ B,\ \mathrm{add},\ \mathrm{transpose},\ \mathrm{transpose}]`

Place a caller's continuation $`k=[\mathrm{transpose}]` after $`G(E)`, and start with the saved stack $`s=[D]`. As in Chapters 6 and 9, $`A` and $`B` have shape 2×3, $`D` has shape 3×1, and $`S=A+B` has shape 2×3 with rows $`[-1,0,1]` and $`[2,3,4]`. Under $`ρ_A`, where $`x↦A`, one big-step evaluation derivation yields $`\mathrm{ok}(S)`. On the machine, those five instructions take five small steps and stop right before the continuation $`k`.

:::table +header
*
  * Step
  * Remaining code
  * Stack, top first
*
  * 0
  * `[load x, push B, add, transpose, transpose, transpose]`
  * `[D]`
*
  * 1
  * `[push B, add, transpose, transpose, transpose]`
  * `[A, D]`
*
  * 2
  * `[add, transpose, transpose, transpose]`
  * `[B, A, D]`
*
  * 3
  * `[transpose, transpose, transpose]`
  * `[S, D]`
*
  * 4
  * `[transpose, transpose]`
  * `[τ(S), D]`
*
  * 5
  * `[transpose]`
  * `[S, D]`
:::

After step 5, $`τ(τ(S))` equals $`S` by Theorem 1.5. Notice where the simulation stops: the remaining code is the caller's continuation $`[\mathrm{transpose}]`, and the stack is $`[S,D]`, which places the source value $`S` directly above the saved stack $`[D]`. The continuation has not started yet, and the saved matrix $`D` was never disturbed.

Now keep the same code $`G(E)++[\mathrm{transpose}]` and the same initial stack $`[D]`, but switch to $`ρ_D`, where $`x↦D`. In the source semantics, $`x+⟨B⟩` raises the first error $`d_{DB}=\mathrm{mismatch}(3×1,\,2×3)`, and both surrounding transposes propagate that error without inspecting any matrix. On the machine, step 1 loads $`D` to give $`[D,D]`, step 2 pushes $`B` to give $`[B,D,D]`, and step 3 executes `add` on left operand $`D` (3×1) and right operand $`B` (2×3). Rule AddError immediately enters $`\mathrm{fail}(\mathrm{eval}(d_{DB}))`. The two transposes of $`G(E)` and the caller's continuation $`[\mathrm{transpose}]` never execute.

Both runs follow one geometric picture, called a *simulation diagram*. Along the top sits a source evaluation $`ρ ⊢ e ⇓ R`. Along the bottom sits a finite chain of machine steps starting from $`⟨G(e)++k,\,s⟩` and reaching some machine state $`σ`. Along the right edge sits a matching relation that ties $`R` to $`σ` with respect to $`k` and $`s`.

```
  source:    (ρ, e)  ────────── Evaluates ──────────▶  R
                │                                      │
          compile e ++ k                          Matches k s
                ▼                                      ▼
  machine:  ⟨G(e) ++ k, s⟩  ────── MStar ──────────▶   σ
```

Two directions of this diagram have different meanings. *Forward simulation* starts with the top edge ($`ρ ⊢ e ⇓ R`) and proves that there exists a bottom chain to a state $`σ` satisfying the right edge. *Backward simulation* starts with a completed bottom chain (when $`k=[]` and $`σ` is final) and proves that there exists a source result $`R` justifying the top and right edges.

We make the right edge precise first.

*Definition 10.1 (Source-to-machine correspondence).* Fix a continuation $`k` and a saved stack $`s`. A source result $`R` *matches* a machine state $`σ`, written $`\mathrm{Matches}\ k\ s\ R\ σ`, when one of two clauses holds:

* if $`R=\mathrm{ok}(m)`, then $`σ=⟨k,\,m::s⟩`;
* if $`R=\mathrm{error}(d)`, then $`σ=\mathrm{fail}(\mathrm{eval}(d))`.

Two details in Definition 10.1 deserve attention. First, when the source succeeds, the continuation $`k` must remain intact as the pending code and $`s` must remain intact below $`m`. That condition prevents a buggy compiler from silently consuming caller instructions or overwriting saved stack slots. Second, when the source fails with $`d`, the machine enters $`\mathrm{fail}(\mathrm{eval}(d))` regardless of $`k` and $`s`. A failure state discards remaining code, and `Matches` never relates any source result to $`\mathrm{fail}(\mathrm{stackUnderflow}(n))`, so any state matched to a source result is automatically free of stack underflow.

Define `Matches` by pattern matching on the source result and check the two endpoints of the $`E` traces above.

```lean
def Matches (k : List Instr) (s : Stack) : Result → State → Prop
  | .ok m, σ => σ = .run k (m :: s)
  | .error d, σ => σ = .fail (.eval d)

example : Matches [.transpose] [D] (.ok S) (.run [.transpose] [S, D]) := rfl

example : Matches [.transpose] [D] (.error dDB) (.fail (.eval dDB)) := rfl
```

Both examples close by `rfl` because `Matches` reduces to an equality on the matching constructor of `Result`. When $`R` is known to be `.ok m`, `Matches k s (.ok m) σ` is definitionally `σ = .run k (m :: s)`. When $`R` is `.error d`, it is definitionally `σ = .fail (.eval d)`. That definitional equality lets `subst` eliminate the intermediate state variable `σ` cleanly in the proofs that follow.

# Forward simulation: induction on a derivation
%%%
tag := "forward-simulation"
%%%

Every big-step evaluation derivation in Chapter 3 decomposes into smaller derivations for subexpressions. Forward simulation turns each of those eight rules into a corresponding chain of machine steps. Just as in Chapter 7, we must keep both the continuation $`k` and the saved stack $`s` universally quantified in the induction hypothesis. When compiling $`T(e)`, the subexpression $`e` runs with the extended continuation $`\mathrm{transpose}::k`. When compiling $`l+r`, the left subexpression $`l` runs with continuation $`G(r)++(\mathrm{add}::k)` on stack $`s`, and if $`l` succeeds with $`a`, the right subexpression $`r` runs with continuation $`\mathrm{add}::k` on the deeper stack $`a::s`.

:::annotatedFormula
$`(\rho \vdash e \Downarrow R) \;\Longrightarrow\; \forall k\ s,\; \exists \sigma,\; \langle G(e) \mathbin{+\!+} k,\, s\rangle \to_\rho^* \sigma \;\land\; \mathrm{Matches}\ k\ s\ R\ \sigma`

*Generalized continuation (`∀ k`)*: lets `T(e)` instantiate `ih` at `.transpose :: k` and `l + r` instantiate `ihl` at `G(r) ++ .add :: k` without cutting small-step chains open by hand.

*Generalized saved stack (`∀ s`)*: lets the right operand `r` of `l + r` instantiate `ihr` at the deeper stack `a :: s` left behind by `l`.
:::

*Proof strategy.* Prove `forward` by *rule induction* on `h : Evaluates ρ e R` while generalizing *both* `k` and `s` (`induction h generalizing k s with`). When a left subexpression succeeds (`hml : Matches ... (.ok a) σl`), `Matches` reduces definitionally to `σl = .run (compile r ++ .add :: k) (a :: s)`, so `subst hml` makes the endpoint of `hl` syntactically identical to the starting state of `hr'`, allowing `MStar.trans` to snap the sub-chains together end to end.

*Theorem 10.2 (Forward simulation).* For every environment $`ρ`, expression $`e`, source result $`R`, continuation $`k` and stack $`s`, if $`ρ ⊢ e ⇓ R`, then there exists a machine state $`σ` such that

$$`\langle G(e)++k,\,s\rangle \to_ρ^* σ \quad\text{and}\quad \mathrm{Matches}\ k\ s\ R\ σ.`

_Proof._ By rule induction on the derivation of $`ρ ⊢ e ⇓ R`, generalizing $`k` and $`s`.

* *Lit and Var.* For $`⟨m⟩`, $`G(⟨m⟩)++k=\mathrm{push}\ m::k`. One Push step reaches $`⟨k,\,m::s⟩`, and an empty chain finishes at that state, which matches $`\mathrm{ok}(m)`. For $`x`, one Load step reaches $`⟨k,\,ρ(x)::s⟩`, matching $`\mathrm{ok}(ρ(x))`.
* *TransOk.* Suppose $`ρ ⊢ e ⇓ \mathrm{ok}(m)`. Apply the induction hypothesis to $`e` with continuation $`\mathrm{transpose}::k` and stack $`s`. That yields a chain from $`⟨G(e)++(\mathrm{transpose}::k),\,s⟩` to $`⟨\mathrm{transpose}::k,\,m::s⟩`. Regrouping list concatenation identifies $`(G(e)++[\mathrm{transpose}])++k` with $`G(e)++(\mathrm{transpose}::k)`. Appending one Trans step via `MStar.trans` reaches $`⟨k,\,τ(m)::s⟩`, matching $`\mathrm{ok}(τ(m))`.
* *TransError.* Suppose $`ρ ⊢ e ⇓ \mathrm{error}(d)`. The induction hypothesis with continuation $`\mathrm{transpose}::k` and stack $`s` already reaches $`\mathrm{fail}(\mathrm{eval}(d))`. Because an error state matches under any continuation, regrouping the starting code finishes the case with no extra step.
* *AddLeftError.* Suppose $`ρ ⊢ l ⇓ \mathrm{error}(d)`. Apply the induction hypothesis to $`l` with continuation $`G(r)++(\mathrm{add}::k)` and stack $`s`. It reaches $`\mathrm{fail}(\mathrm{eval}(d))`. Regrouping $`((G(l)++G(r))++[\mathrm{add}])++k` into $`G(l)++(G(r)++(\mathrm{add}::k))` closes the case without touching $`G(r)` or `add`.
* *AddRightError.* Suppose $`ρ ⊢ l ⇓ \mathrm{ok}(a)` and $`ρ ⊢ r ⇓ \mathrm{error}(d)`. The left induction hypothesis with continuation $`G(r)++(\mathrm{add}::k)` and stack $`s` reaches $`⟨G(r)++(\mathrm{add}::k),\,a::s⟩`. The right induction hypothesis with continuation $`\mathrm{add}::k` and stack $`a::s` continues from that exact state to $`\mathrm{fail}(\mathrm{eval}(d))`. `MStar.trans` joins the two chains, and list associativity aligns the starting code.
* *AddOk.* Suppose $`ρ ⊢ l ⇓ \mathrm{ok}(a)`, $`ρ ⊢ r ⇓ \mathrm{ok}(b)`, $`a.\mathrm{rows}=b.\mathrm{rows}` and $`a.\mathrm{cols}=b.\mathrm{cols}`. The left induction hypothesis reaches $`⟨G(r)++(\mathrm{add}::k),\,a::s⟩`. The right induction hypothesis continues to $`⟨\mathrm{add}::k,\,b::a::s⟩`. Since the shapes agree, `addMatrices_ok` supplies $`\mathrm{addMatrices}\ a\ b=\mathrm{ok}(\mathrm{sumMatrix}\ a\ b\ hr\ hc)`, so one AddOk step reaches $`⟨k,\,\mathrm{sumMatrix}\ a\ b\ hr\ hc::s⟩`. Composing the three pieces with `MStar.trans` and regrouping the starting code completes the case.
* *AddMismatch.* Suppose $`ρ ⊢ l ⇓ \mathrm{ok}(a)`, $`ρ ⊢ r ⇓ \mathrm{ok}(b)` and the shapes differ. The two induction hypotheses reach $`⟨\mathrm{add}::k,\,b::a::s⟩` as before. Now `addMatrices_mismatch` supplies $`\mathrm{addMatrices}\ a\ b=\mathrm{error}(\mathrm{mismatch}(\mathrm{shape}\ a,\,\mathrm{shape}\ b))`, so one AddError step enters the matching failure state. □

Before reading the Lean proof, inspect how the proof state evolves inside the `addOk` branch. Several arguments of `Evaluates.addOk` — namely `l`, `r`, `a` and `b` — are implicit in Chapter 3's declaration, so a plain pattern `| addOk ... =>` would hide `r`, `a` and `b` behind inaccessible names. Writing `@addOk _ r a b _ _ hr hc ihl ihr` exposes the implicit parameters we need (`r`, `a` and `b`) while discarding the ones we do not reference (`l` and the two child derivations) with `_`.

:::table +header
*
  * After tactic
  * Key hypotheses in context
  * Goal `⊢`
*
  * `| @addOk _ r a b _ _ hr hc ihl ihr =>`
  * `ihl : ∀ k s, ∃ σ, MStar ρ (.run (compile l✝ ++ k) s) σ ∧ Matches k s (.ok a) σ`, `ihr : ∀ k s, ∃ σ, MStar ρ (.run (compile r ++ k) s) σ ∧ Matches k s (.ok b) σ`
  * `∃ σ, MStar ρ (.run (compile (l✝.add r) ++ k) s) σ ∧ Matches k s (.ok (sumMatrix a b hr hc)) σ`
*
  * `obtain ⟨σl, hl, hml⟩ := ...`; `obtain ⟨σr, hr', hmr⟩ := ...`
  * `hl : MStar ρ (.run (compile l✝ ++ (compile r ++ .add :: k)) s) σl`, `hml : Matches (compile r ++ .add :: k) s (.ok a) σl`, `hr' : MStar ρ (.run (compile r ++ .add :: k) (a :: s)) σr`, `hmr : Matches (.add :: k) (a :: s) (.ok b) σr`
  * `∃ σ, MStar ρ (.run (compile (l✝.add r) ++ k) s) σ ∧ Matches k s (.ok (sumMatrix a b hr hc)) σ`
*
  * `subst hml`; `subst hmr`
  * `hl : MStar ρ (.run (compile l✝ ++ (compile r ++ .add :: k)) s) (.run (compile r ++ .add :: k) (a :: s))`, `hr' : MStar ρ (.run (compile r ++ .add :: k) (a :: s)) (.run (.add :: k) (b :: a :: s))`
  * `∃ σ, MStar ρ (.run (compile (l✝.add r) ++ k) s) σ ∧ Matches k s (.ok (sumMatrix a b hr hc)) σ`
*
  * `refine ⟨.run k (sumMatrix a b hr hc :: s), ?_, rfl⟩`
  * `hl` and `hr'` end-to-end as above
  * `MStar ρ (.run (compile (l✝.add r) ++ k) s) (.run k (sumMatrix a b hr hc :: s))`
:::

Look closely at the third row. Before `subst`, `hl` ends at an abstract state `σl` and `hr'` begins at `.run (compile r ++ .add :: k) (a :: s)`, so `MStar.trans hl hr'` would not typecheck. Substituting `hml` replaces `σl` everywhere with that exact intermediate state, making the endpoint of `hl` identical to the start of `hr'`. Substituting `hmr` likewise makes the endpoint of `hr'` match the starting state of the final `addOk` step. Finally, `simpa [compile, List.append_assoc] using hstep` rewrites the starting code `(compile l ++ compile r ++ [.add]) ++ k` to match `hl`.

State and prove Theorem 10.2 in Lean, then instantiate it on both derivations of $`E` from Chapter 3.

```lean
theorem forward {ρ : Env} {e : Expr} {R : Result}
    (h : Evaluates ρ e R) (k : List Instr) (s : Stack) :
    ∃ σ, MStar ρ (.run (compile e ++ k) s) σ ∧ Matches k s R σ := by
  induction h generalizing k s with
  | lit m =>
    exact ⟨.run k (m :: s), .step (.push m k s) (.refl (.run k (m :: s))), rfl⟩
  | var x =>
    exact ⟨.run k (ρ x :: s), .step (.load x k s) (.refl (.run k (ρ x :: s))), rfl⟩
  | @transOk _ m _ ih =>
    obtain ⟨σ, hσ, hm⟩ := ih (.transpose :: k) s
    subst hm
    refine ⟨.run k (transpose m :: s), ?_, rfl⟩
    simp only [compile, List.append_assoc, List.cons_append, List.nil_append]
    exact MStar.trans hσ (.step (.trans k m s) (.refl (.run k (transpose m :: s))))
  | transError _ ih =>
    obtain ⟨σ, hσ, hm⟩ := ih (.transpose :: k) s
    refine ⟨σ, ?_, hm⟩
    simpa [compile, List.append_assoc] using hσ
  | addLeftError r _ ih =>
    obtain ⟨σ, hσ, hm⟩ := ih (compile r ++ .add :: k) s
    refine ⟨σ, ?_, hm⟩
    simpa [compile, List.append_assoc] using hσ
  | @addRightError _ r a _ _ _ ihl ihr =>
    obtain ⟨σl, hl, hml⟩ := ihl (compile r ++ .add :: k) s
    obtain ⟨σr, hr, hmr⟩ := ihr (.add :: k) (a :: s)
    subst hml
    refine ⟨σr, ?_, hmr⟩
    simpa [compile, List.append_assoc] using MStar.trans hl hr
  | @addOk _ r a b _ _ hr hc ihl ihr =>
    obtain ⟨σl, hl, hml⟩ := ihl (compile r ++ .add :: k) s
    obtain ⟨σr, hr', hmr⟩ := ihr (.add :: k) (a :: s)
    subst hml
    subst hmr
    refine ⟨.run k (sumMatrix a b hr hc :: s), ?_, rfl⟩
    have hstep := MStar.trans hl (MStar.trans hr'
      (.step (.addOk (addMatrices_ok a b hr hc))
        (.refl (.run k (sumMatrix a b hr hc :: s)))))
    simpa [compile, List.append_assoc] using hstep
  | @addMismatch _ r a b _ _ hne ihl ihr =>
    obtain ⟨σl, hl, hml⟩ := ihl (compile r ++ .add :: k) s
    obtain ⟨σr, hr', hmr⟩ := ihr (.add :: k) (a :: s)
    subst hml
    subst hmr
    refine ⟨.fail (.eval (.shapeMismatch (shape a) (shape b))), ?_, rfl⟩
    have hstep := MStar.trans hl (MStar.trans hr'
      (.step (.addError (addMatrices_mismatch a b hne))
        (.refl (.fail (.eval (.shapeMismatch (shape a) (shape b)))))))
    simpa [compile, List.append_assoc] using hstep

example : ∃ σ, MStar ρA (.run (compile bigE ++ [.transpose]) [D]) σ ∧
    Matches [.transpose] [D] (.ok S) σ :=
  forward example_ok [.transpose] [D]

example : ∃ σ, MStar ρD (.run (compile bigE ++ [.transpose]) [D]) σ ∧
    Matches [.transpose] [D] (.error dDB) σ :=
  forward example_error [.transpose] [D]
```

Notice how directly the two examples mirror the two hand traces of §10.1. Chapter 3 already constructed `example_ok : Evaluates ρA bigE (.ok S)` and `example_error : Evaluates ρD bigE (.error dDB)`. Applying `forward` with continuation `[.transpose]` and stack `[D]` turns each source derivation into an existential machine-chain witness in one line, without repeating a single step by hand.

# Backward simulation: what determinism buys
%%%
tag := "backward-simulation"
%%%

Forward simulation says: every source outcome is realized by _some_ machine execution. Read as a guarantee about a compiled binary, that is not quite what a user runs. In practice you run the compiled code on a machine, watch it arrive at a final state $`σ`, and ask whether $`σ` is justified by the source program. If the target machine could both simulate the source and also produce arbitrary unrelated outputs, forward simulation would still hold, yet the compiled program could misbehave whenever you run it.

Backward simulation answers the user's question: _every_ completed machine execution of $`G(e)` reflects a valid source evaluation of $`e`. Proving backward simulation directly by induction on the machine step chain `MStar` is awkward, because an intermediate machine state inside $`G(l+r)` has half-consumed instructions and partial stack frames that do not correspond to any standalone source expression.

Instead, we exploit two structural properties we already proved:

1. *Source totality* (`eval_has_derivation`, Theorem 3.3): every expression $`e` has a source derivation $`ρ ⊢ e ⇓ \mathrm{eval}\ ρ\ e`.
1. *Machine determinism* (`MStar.final_unique`, Corollary 9.9): two chains starting from the same state that both reach final states must reach the _exact same_ final state.

Combine those two facts with forward simulation on the empty continuation $`k=[]`. Forward simulation produces a chain from $`⟨G(e)++[],\,s⟩` to some state $`σ'` matching $`\mathrm{eval}\ ρ\ e`. Stripping $`++[]` via `List.append_nil` gives a chain from $`⟨G(e),\,s⟩` to $`σ'`. Because $`k=[]`, both clauses of `Matches [] s` produce a final state: either $`⟨[],\,m::s⟩` or $`\mathrm{fail}(\mathrm{eval}(d))`. Therefore $`σ'` is final. Since the observed execution also starts at $`⟨G(e),\,s⟩` and ends at a final state $`σ`, Corollary 9.9 forces $`σ=σ'`. Replacing $`σ'` with $`σ` inside `Matches` finishes the proof in three steps.

*Theorem 10.3 (Backward simulation).* For every environment $`ρ`, expression $`e`, stack $`s` and machine state $`σ`, if $`⟨G(e),\,s⟩ \to_ρ^* σ` and $`\mathrm{Final}(σ)`, then there exists a source result $`R` such that

$$`ρ ⊢ e ⇓ R \quad\text{and}\quad \mathrm{Matches}\ []\ s\ R\ σ.`

Why does Theorem 10.3 require $`k=[]`? Remember §7.6.3: once a caller appends a continuation $`k` after $`G(e)`, the final state at the end of $`G(e)++k` reflects the continuation's computation, not just $`e`. Stopping with $`k=[]` isolates the behavior of the generated code itself.

Prove Theorem 10.3 in Lean using `forward`, `eval_has_derivation`, `List.append_nil`, and `MStar.final_unique`.

```lean
theorem backward {ρ : Env} {e : Expr} {s : Stack} {σ : State}
    (h : MStar ρ (.run (compile e) s) σ) (hf : Final σ) :
    ∃ R, Evaluates ρ e R ∧ Matches [] s R σ := by
  obtain ⟨σ', hσ', hm⟩ := forward (eval_has_derivation ρ e) [] s
  rw [List.append_nil] at hσ'
  have hf' : Final σ' := by
    cases he : eval ρ e with
    | ok m =>
      rw [he] at hm
      simp only [Matches] at hm
      subst hm
      trivial
    | error d =>
      rw [he] at hm
      simp only [Matches] at hm
      subst hm
      trivial
  exact ⟨eval ρ e, eval_has_derivation ρ e,
    (MStar.final_unique h hσ' hf hf') ▸ hm⟩
```

Notice the line `rw [List.append_nil] at hσ'`. Applying `forward` with `k = []` leaves the hypothesis `hσ'` with starting code `compile e ++ []`, whereas `h` has starting code `compile e`. Because `++` recurses on its left list, `compile e ++ []` is not definitionally equal to `compile e` for an unknown expression `e`. Rewriting `hσ'` with `List.append_nil` aligns the two starting states so `MStar.final_unique h hσ' hf hf'` applies directly.

The exact same setup — running `forward` with `k = []` and splitting on `eval ρ e` — immediately gives a small-step companion to Corollary 7.3 (`compile_no_underflow`). Not only does generated code never underflow; it always reaches a final state in finitely many steps, and that final state is never `stackUnderflow n`.

*Corollary 10.4 (Progress without underflow).* For every environment $`ρ`, expression $`e` and stack $`s`, there exists a final state $`σ` such that $`⟨G(e),\,s⟩ \to_ρ^* σ` and $`σ ≠ \mathrm{fail}(\mathrm{stackUnderflow}(n))` for every $`n`.

Prove Corollary 10.4 by instantiating `forward` at `eval_has_derivation ρ e` and `k = []`.

```lean
theorem compiled_progress (ρ : Env) (e : Expr) (s : Stack) :
    ∃ σ, MStar ρ (.run (compile e) s) σ ∧ Final σ ∧
      ∀ n, σ ≠ .fail (.stackUnderflow n) := by
  obtain ⟨σ, hσ, hm⟩ := forward (eval_has_derivation ρ e) [] s
  rw [List.append_nil] at hσ
  cases he : eval ρ e with
  | ok m =>
    rw [he] at hm
    simp only [Matches] at hm
    subst hm
    refine ⟨.run [] (m :: s), hσ, trivial, ?_⟩
    intro n hne
    cases hne
  | error d =>
    rw [he] at hm
    simp only [Matches] at hm
    subst hm
    refine ⟨.fail (.eval d), hσ, trivial, ?_⟩
    intro n hne
    cases hne
```

In both branches, `cases hne` closes the inequality because `.run [] (m :: s)` and `.fail (.eval d)` have different constructors from `.fail (.stackUnderflow n)`. Together, Theorem 10.3 and Corollary 10.4 completely characterize the small-step behavior of compiled expressions: every compiled expression reaches a unique final state, never underflows, and agrees with the source semantics whether the source succeeds or fails.

# The chain of theorems: answering the book's question
%%%
tag := "theorem-chain"
%%%

Chapter 1 opened with a concrete question about compilers: may a compiler erase two adjacent transposes before seeing the input, and can we prove that the optimized, compiled program still computes what the source expression meant? Across ten chapters we built four independent components — a shape checker, an optimizer, a code generator, and a small-step stack machine — and proved a focused theorem for each. Now we compose them into one statement.

Follow the hypotheses and intermediate facts from left to right. Suppose an environment $`ρ` fits a shape environment $`Γ` (`Fits Γ ρ`) and an expression $`e` passes the shape check with shape $`sh` (`HasShape Γ e sh`).

1. *Optimization preserves shape* (Theorem 8.9, `opt_hasShape`): `HasShape Γ (opt e) sh`.
1. *Safety of the optimized expression* (Theorem 8.6, `safety`): there exists a matrix $`m` with `eval ρ (opt e) = .ok m` and `shape m = sh`.
1. *Semantic preservation of optimization* (Theorem 5.3, `opt_equiv`): since `eval ρ (opt e) = eval ρ e`, the original source expression evaluates to that same matrix, `eval ρ e = .ok m`.
1. *Derivation existence* (Theorem 3.3, `eval_has_derivation`): turning `eval ρ (opt e) = .ok m` into a big-step derivation yields `Evaluates ρ (opt e) (.ok m)`.
1. *Forward simulation* (Theorem 10.2, `forward`): for every continuation $`k` and saved stack $`s`, the machine steps from $`⟨G(\mathrm{opt}(e))++k,\,s⟩` to $`⟨k,\,m::s⟩` in finitely many small steps.

*Theorem 10.5 (The compiler theorem chain).* Suppose $`\mathrm{Fits}\ Γ\ ρ` and $`Γ ⊢ e : sh`. Then for every continuation $`k` and initial stack $`s`, there exists a matrix $`m` such that

$$`\mathrm{eval}\ ρ\ e = \mathrm{ok}(m), \qquad \mathrm{shape}(m) = sh, \qquad \langle G(\mathrm{opt}(e))++k,\,s\rangle \to_ρ^* \langle k,\,m::s\rangle.`

Notice that Theorem 10.5 never mentions errors in its conclusion, because the static shape check rules out every runtime mismatch before the machine takes its first step. And if $`k=[]`, Corollary 9.9 (`MStar.final_unique`) ensures that `⟨[], m :: s⟩` is the _only_ final state the machine can reach.

State and prove Theorem 10.5, instantiate it on $`E` under $`Γ_A` and $`ρ_A`, and inspect the two concrete machine runs.

```lean
theorem pipeline {Γ : ShapeEnv} {ρ : Env} {e : Expr} {sh : Shape}
    (hfit : Fits Γ ρ) (h : HasShape Γ e sh) (k : List Instr) (s : Stack) :
    ∃ m, eval ρ e = .ok m ∧ shape m = sh ∧
      MStar ρ (.run (compile (opt e) ++ k) s) (.run k (m :: s)) := by
  obtain ⟨m, hm, hs⟩ := safety hfit (opt_hasShape h)
  have hsrc : eval ρ e = .ok m := (opt_equiv e ρ).symm.trans hm
  have hderiv : Evaluates ρ (opt e) (.ok m) := hm ▸ eval_has_derivation ρ (opt e)
  obtain ⟨σ, hσ, hmatch⟩ := forward hderiv k s
  simp only [Matches] at hmatch
  subst hmatch
  exact ⟨m, hsrc, hs, hσ⟩

example : ∃ m, eval ρA bigE = .ok m ∧ shape m = (2, 3) ∧
    MStar ρA (.run (compile (opt bigE) ++ [.transpose]) [D])
      (.run [.transpose] [m, D]) :=
  pipeline fitsA bigE_shape [.transpose] [D]
```

Evaluate the optimized code with continuation `[.transpose]` on `[D]` under $`ρ_A`, and the unoptimized code with the same continuation and stack under $`ρ_D`.

```lean (name := ch10Runs)
#eval observeStack (run ρA (compile (opt bigE) ++ [.transpose]) [D])
#eval observeStack (run ρD (compile bigE ++ [.transpose]) [D])
```

```leanOutput ch10Runs
Chapter06.Observation.ok [((3, 2), [[-1, 2], [0, 3], [1, 4]]), ((3, 1), [[2], [1], [0]])]
```

```leanOutput ch10Runs
Chapter06.Observation.error (Chapter06.VMError.eval (Chapter02.EvalError.shapeMismatch (3, 1) (2, 3)))
```

In the first output, `compile (opt bigE)` leaves `[S, D]` on the stack by Theorem 10.5. The caller's continuation `[.transpose]` then transposes `S` (2×3) into `τ(S)` (3×2) with rows `[-1, 2]`, `[0, 3]` and `[1, 4]`, leaving `D` below it. In the second output, `ρD` does not fit `ΓA`, so Theorem 10.5 does not apply. Instead Theorem 10.2 predicts the exact failure state `shapeMismatch (3, 1) (2, 3)` before the continuation runs.

To watch every link of Theorem 10.5 compose on an expression with both nested addition and an internal transpose pair, trace $`e_{\star}=⟨B⟩+T(T(x+⟨B⟩))` from §8.6 and §9.5 under $`Γ_A` and $`ρ_A`, with *continuation* $`k=[\mathrm{transpose}]` and saved *stack* $`s=[D]`. Each pass hands a sharper invariant to the next, and inside `forward` on $`\mathrm{opt}(e_{\star})=⟨B⟩+(x+⟨B⟩)`, the generalized `(k', s')` parameters instantiate four times so that the individual `MStar` sub-chains snap together end to end via `MStar.trans` without inspecting one another's *instructions*.

:::table +header
*
  * Pipeline link
  * Input fact on $`e_{\star}`
  * Theorem / `(k', s')` instantiation
  * Output invariant / `MStar` transition
*
  * 1. Shape preservation
  * `HasShape ΓA (.add (.lit B) bigE) (2, 3)`
  * `opt_hasShape` (Theorem 8.9)
  * `HasShape ΓA (⟨B⟩ + (x + ⟨B⟩)) (2, 3)`
*
  * 2. Static safety & equivalence
  * `Fits ΓA ρA` and optimized shape `(2, 3)`
  * `safety` (8.6) + `opt_equiv` (5.3)
  * `eval ρA e_star = eval ρA (opt e_star) = .ok (B + S)` ($`2\times 3`, rows $`[[0,1,2],[3,4,5]]`)
*
  * 3. Big-step derivation
  * `eval ρA (opt e_star) = .ok (B + S)`
  * `eval_has_derivation` (Theorem 3.3)
  * `Evaluates ρA (⟨B⟩ + (x + ⟨B⟩)) (.ok (B + S))`
*
  * 4a. `forward` outer left `⟨B⟩`
  * `Evaluates ρA ⟨B⟩ (.ok B)`
  * `k₁ = [load x, push B, add, add, transpose]`, `s₁ = [D]`
  * `⟨[push B, load x, push B, add, add, transpose], [D]⟩ →* ⟨k₁, [B, D]⟩`
*
  * 4b. `forward` inner left `x`
  * `Evaluates ρA x (.ok A)`
  * `k₃ = [push B, add, add, transpose]`, `s₃ = [B, D]`
  * `⟨k₁, [B, D]⟩ →* ⟨k₃, [A, B, D]⟩`
*
  * 4c. `forward` inner right `⟨B⟩` + `AddOk`
  * `Evaluates ρA ⟨B⟩ (.ok B)`, `A + B = S`
  * `k₄ = [add, add, transpose]`, `s₄ = [A, B, D]`
  * `⟨k₃, [A, B, D]⟩ →* ⟨k₄, [B, A, B, D]⟩ → ⟨[add, transpose], [S, B, D]⟩`
*
  * 4d. `forward` outer `AddOk` (`pipeline`)
  * `B + S` of shape `(2, 3)`
  * `k = [transpose]`, `s = [D]`
  * `⟨[add, transpose], [S, B, D]⟩ → ⟨[transpose], [B + S, D]⟩` (`Matches [.transpose] [D]`)
:::

```lean -keep
def nestedPipelineExpr : Expr := .add (.lit Chapter04.B) bigE

example : ∃ m, eval ρA nestedPipelineExpr = .ok m ∧ shape m = (2, 3) ∧
    MStar ρA (.run (compile (opt nestedPipelineExpr) ++ [.transpose]) [D])
      (.run [.transpose] [m, D]) :=
  pipeline fitsA (.add (.lit Chapter04.B) bigE_shape) [.transpose] [D]

#guard observeStack (run ρA (compile (opt nestedPipelineExpr) ++ [.transpose]) [D]) ==
  .ok [((3, 2), [[0, 3], [1, 4], [2, 5]]), ((3, 1), [[2], [1], [0]])]
```

The proof of `pipeline` is seven lines long, and that brevity is the whole point of modular verification. We did not need a giant induction over shape derivations, optimization traversals, and instruction lists all at once. Each chapter isolated one invariant with its own clean interface: `opt_hasShape` keeps shapes, `safety` eliminates errors, `opt_equiv` preserves meaning, `eval_has_derivation` bridges functions to rules, and `forward` bridges rules to machine steps. Replacing the optimizer with another pass that satisfies `opt_hasShape` and `opt_equiv` would leave `pipeline` intact.

Equally important is stating plainly what Theorem 10.5 does _not_ prove. It proves nothing about speed or memory footprint, because none of our definitions assign a time or space cost to instructions. It does not prove that the stack machine matches physical CPU or GPU hardware, nor does it model floating-point rounding, broadcasting, matrix multiplication, local variable bindings or register allocation. Lean verifies that the proofs follow from the definitions written in these ten chapters; whether those definitions accurately capture a compiler you want to trust is a judgment made by reading the definitions themselves.

# The distance to real compilers
%%%
tag := "real-compilers"
%%%

Our compiler has one optimization pass and one code-generation pass, yet the proof pattern we just built is the exact backbone used in industrial-strength verified compilers and modern array-compiler stacks. Comparing the two highlights both what scales directly and where real engineering complexity enters.

## CompCert's simulation chain
%%%
tag := "compcert-chain"
%%%

CompCert is a verified optimizing C compiler whose correctness theorem is machine-checked in Rocq (formerly Coq). Instead of translating C straight to assembly, CompCert passes a program through roughly twenty intermediate languages — from CompCert C through Clight, Cminor, RTL (register transfer language), LTL, Mach and finally target assembly (x86, ARM, RISC-V and others). Each pass transforms one intermediate representation into the next: front-end elaboration, instruction selection, constant propagation, common subexpression elimination, dead-code elimination, register allocation, and stack-frame layout.

Each pass comes with its own forward simulation theorem relating the small-step semantics of its input language to the small-step semantics of its output language. Forward simulations compose transitively: if pass 1 simulates $`L_0` in $`L_1` and pass 2 simulates $`L_1` in $`L_2`, then their composition simulates $`L_0` in $`L_2`. Chaining all twenty proofs produces one end-to-end forward simulation from C to assembly. At the very end, CompCert applies the trick of §10.3: target assembly execution is deterministic (given external I/O responses), so the composed forward simulation implies a backward simulation. Every observable behavior of the compiled assembly is therefore a valid behavior of the source C program.

Where CompCert goes far beyond Toy JAX is in the richness of its semantics. C programs can allocate and alias memory, contain undefined behavior, interact with the outside world through system calls and run forever. CompCert's `Matches` relation must therefore carry a memory injection relating source and target memory blocks, and its simulation diagrams track infinite traces of observable I/O events rather than single return values. Some passes, such as instruction scheduling or dead-store elimination, also require proving that silent target steps cannot loop forever. Yet the architectural separation — per-pass forward simulations composed in sequence, inverted once via target determinism — is identical to Theorem 10.2 and Theorem 10.3.

## JAX, StableHLO and XLA
%%%
tag := "jax-xla-stages"
%%%

Modern machine-learning compilers face the same multi-stage structure in an array setting. When you write a numerical function in Python with JAX, JAX does not execute Python bytecode on an accelerator. First, it traces the function with abstract values that track array shapes and element types — the industrial counterpart of Chapter 8's `shapeOf`, exposed directly to users as `jax.eval_shape`. That trace produces a *jaxpr*, a typed functional intermediate representation of primitive array operations.

Next, JAX lowers the jaxpr into StableHLO, a portable dialect of tensor operations, and hands the result to XLA (Accelerated Linear Algebra). XLA runs dozens of passes, including algebraic simplifications like our transpose-pair elimination and layout assignment for row-major or column-major memory orders. It also performs operator fusion so intermediate arrays stay in registers instead of device memory, buffer assignment, and code generation for CPUs, GPUs or TPUs.

Toy JAX deliberately strips away the parts that make XLA hard to verify: dynamic ranks, broadcasting rules, floating-point non-associativity (where $`(a+b)+c` and $`a+(b+c)` can differ by rounding error), matrix multiplication, parallel threads and hardware memory hierarchies. Even so, every stage of our ten-chapter pipeline maps to a real counterpart. `shapeOf` mirrors abstract shape inference, `Expr` mirrors a jaxpr, `opt` mirrors an algebraic simplification pass, and `compile` mirrors lowering to target instructions. Together, `pipeline` states the cross-stage guarantee that formal verification aims to bring to array compilers.

# Going further
%%%
tag := "ch10-going-further"
%%%

## Breaking backward simulation with one nondeterministic instruction
%%%
tag := "nondeterministic-counterexample"
%%%

In §10.3 we deduced backward simulation (`backward`) from forward simulation (`forward`) and machine determinism (`MStar.final_unique`). Was determinism genuinely necessary, or could we have proved backward simulation without it? One extra rule answers the question decisively.

Extend the small-step relation `MStep` with a nondeterministic choice on `transpose`: besides performing the ordinary transpose step, the extended machine may also _skip_ the transpose and leave the top matrix unchanged. Call this extended single-step relation `FlipStep` and its reflexive-transitive closure `FlipStar`.

$$`\dfrac{\sigma \to_ρ \tau}{\sigma \to_ρ^{\mathrm{flip}} \tau}\;\textsf{Base}
\qquad
\dfrac{}{\langle \mathrm{transpose}::c,\,m::s\rangle \to_ρ^{\mathrm{flip}} \langle c,\,m::s\rangle}\;\textsf{Keep}`

Because `Base` includes every step of `MStep`, any `MStar` chain lifts directly to a `FlipStar` chain. Therefore *forward simulation still holds* for `FlipStar`: every source derivation $`ρ ⊢ e ⇓ R` still has a matching `FlipStar` run.

Now run $`G(T(x))=[\mathrm{load}\ x,\ \mathrm{transpose}]` on the empty stack under $`ρ_A`, where $`ρ_A(x)=A` has shape 2×3. Step 1 executes `load x` via `Base` and reaches $`⟨[\mathrm{transpose}],\,[A]⟩`. Step 2 fires `Keep` instead of transposing, reaching the final state $`⟨[],\,[A]⟩`. Yet the source expression $`T(x)` has only one big-step result under $`ρ_A`, namely $`\mathrm{ok}(τ(A))`, where $`τ(A)` has shape 3×2. Because $`A` has 2 rows and $`τ(A)` has 3 rows, `Matches [] [] R (.run [] [A])` fails for every $`R` derivable from $`T(x)`. Backward simulation is false even though forward simulation is true.

Formalize `FlipStep` and `FlipStar` and check both halves of the counterexample in Lean.

```lean -keep
inductive FlipStep (ρ : Env) : State → State → Prop where
  | base {σ τ : State} : MStep ρ σ τ → FlipStep ρ σ τ
  | keep (c : List Instr) (m : Matrix) (s : Stack) :
      FlipStep ρ (.run (.transpose :: c) (m :: s)) (.run c (m :: s))

inductive FlipStar (ρ : Env) : State → State → Prop where
  | refl (σ : State) : FlipStar ρ σ σ
  | step {σ₁ σ₂ σ₃ : State} :
      FlipStep ρ σ₁ σ₂ → FlipStar ρ σ₂ σ₃ → FlipStar ρ σ₁ σ₃

theorem flipLift {ρ : Env} {σ₁ σ₂ : State} (h : MStar ρ σ₁ σ₂) :
    FlipStar ρ σ₁ σ₂ := by
  induction h with
  | refl σ => exact .refl σ
  | step hs _ ih => exact .step (.base hs) ih

theorem flipForward {ρ : Env} {e : Expr} {R : Result}
    (h : Evaluates ρ e R) (k : List Instr) (s : Stack) :
    ∃ σ, FlipStar ρ (.run (compile e ++ k) s) σ ∧ Matches k s R σ := by
  obtain ⟨σ, hσ, hm⟩ := forward h k s
  exact ⟨σ, flipLift hσ, hm⟩

theorem flipReachBad :
    FlipStar ρA (.run (compile (.trans (.var "x"))) []) (.run [] [A]) :=
  .step (.base (.load "x" [.transpose] []))
    (.step (.keep [] A []) (.refl (.run [] [A])))

theorem flipBackwardFails :
    ¬ ∃ R, Evaluates ρA (.trans (.var "x")) R ∧ Matches [] [] R (.run [] [A]) := by
  intro ⟨R, hderiv, hmatch⟩
  cases hderiv with
  | transOk hx =>
    cases hx
    simp only [Matches] at hmatch
    have hta : A = transpose A := by
      injection hmatch with _ hs
      injection hs
    have hrows := congrArg Matrix.rows hta
    revert hrows
    decide
  | transError hx =>
    cases hx
```

The counterexample pinpoints the exact role of Chapter 9's Corollary 9.9. Forward simulation only checks that a good machine execution _exists_. Determinism converts existence into uniqueness, which rules out stray executions like `flipReachBad` and yields backward simulation for free. If a target machine is genuinely nondeterministic — for instance because of concurrent scheduling or unspecified evaluation order — you cannot derive backward simulation from forward simulation alone; you must either prove backward simulation directly or restrict the machine semantics.

## What changes when programs can run forever
%%%
tag := "traces-and-nontermination"
%%%

In §9.6 we saw that adding a single `Repeat` instruction breaks total execution functions like `run`, while small-step relations continue to work cleanly. What happens to forward and backward simulation if both the source and the target can run forever?

Two things change immediately. First, a simulation theorem can no longer wait for a final state `σ` at the end of a big-step derivation, because a diverging source program has no big-step derivation at all. Instead, both languages need small-step relations that label transitions with *observable events* (such as printing a value or calling an external function), and `Matches` becomes an invariant relating source states to target states after every step.

Second, a forward simulation must guard against the *infinite stuttering problem*. Suppose a source state $`s_1` matches target state $`t_1`, and every source step $`s_1 \to s_2` is matched by zero or more target steps $`t_1 \to^* t_2`. If the target takes zero steps forever while the source keeps stepping, a diverging source program could be simulated by a target program that halts or gets stuck.

The reverse problem also occurs: if the target takes internal steps while the source stays still, a terminating source program could be matched to a silently looping target. Real simulation proofs prevent both failures with a well-founded measure, such as a natural number or ordinal, that strictly decreases whenever one side steps without the other.

# Summary
%%%
tag := "ch10-summary"
number := false
%%%

The numbered definitions and theorems of this chapter:

:::table +header
*
  * Number
  * Statement
  * Lean name
*
  * Definition 10.1
  * A source result matches a machine state with respect to continuation $`k` and saved stack $`s`.
  * `Matches`
*
  * Theorem 10.2
  * Forward simulation: every source derivation yields a small-step chain to a matching machine state.
  * `forward`
*
  * Theorem 10.3
  * Backward simulation: every completed chain of generated code matches a valid source derivation.
  * `backward`
*
  * Corollary 10.4
  * Generated code always reaches a final state that is never a stack underflow.
  * `compiled_progress`
*
  * Theorem 10.5
  * End-to-end chain: shape checking, optimization, compilation and small-step execution agree.
  * `pipeline`
:::

All four general theorems depend only on Lean's `propext` axiom, matching Chapters 5, 7, 8 and 9.

```lean (name := ch10Axioms)
#print axioms forward
#print axioms backward
#print axioms compiled_progress
#print axioms pipeline
```

```leanOutput ch10Axioms
'Chapter10.forward' depends on axioms: [propext]
```

```leanOutput ch10Axioms
'Chapter10.backward' depends on axioms: [propext]
```

```leanOutput ch10Axioms
'Chapter10.compiled_progress' depends on axioms: [propext]
```

```leanOutput ch10Axioms
'Chapter10.pipeline' depends on axioms: [propext]
```

The Lean constructs highlighted in this chapter, and where each first appeared:

:::table +header
*
  * Lean construct
  * Use
  * First used
*
  * `| @addOk _ r a b ... =>`
  * Name implicit constructor arguments inside an induction branch.
  * New in §10.2
*
  * `List.append_assoc`
  * Regroup compiled code seams so child chains meet end-to-end.
  * Chapter 7 (§7.3), applied to small-step chains in §10.2
*
  * `obtain` with `subst`
  * Unpack an existential state witness and substitute its `Matches` equality to join chains.
  * `obtain` in §0.7 and `subst` in §7.5, combined on simulation witnesses in §10.2–10.4
*
  * `rw [List.append_nil] at h`
  * Strip `++ []` inside a hypothesis so `MStar.final_unique` aligns starting states.
  * `List.append_nil` in C00-RFL (Chapter 0) and `rw … at` in §3.3, combined in §10.3
:::

::::proofExercise "Board exercise — Why forward simulation needs ∀ k while backward simulation fixes k = []"
Explain both halves of the continuation asymmetry between Theorem 10.2 and Theorem 10.3: (1) where the induction proof of `forward` would get stuck if `forward` were stated only for `k = []`, and (2) why `backward` would actually be *false* if `[]` were replaced by an arbitrary continuation `k` in `MStar ρ (.run (compile e ++ k) s) σ ∧ Final σ → ∃ R, Evaluates ρ e R ∧ Matches k s R σ`.

1. If `forward` fixed `k = []`, then in `transOk` the induction hypothesis for child `e` would give a chain from `⟨compile e, s⟩` to `⟨[], m :: s⟩`, NOT a chain from `⟨compile e ++ [.transpose], s⟩` to `⟨[.transpose], m :: s⟩` (we would need an extra lifting lemma appending continuations onto arbitrary `MStar` chains). Quantifying over `∀ k` avoids that lifting lemma completely!
2. Conversely, if `k = [.transpose]` (nonempty!) and `e = .lit A` succeeds, then running `compile (.lit A) ++ [.transpose]` to a `Final` state `σ` executes `.transpose` too and finishes at `σ = .run [] [transpose A]`. Yet `Matches [.transpose] [] (.ok A) σ` demands `σ = .run [.transpose] [A]`, which is *not* `Final` and does not equal `.run [] [transpose A]`! Setting `k = []` in `backward` ensures `Matches [] s R σ` lands on a `Final` state reflecting `e` alone.
::::

# Further reading
%%%
tag := "ch10-further"
number := false
%%%

* Xavier Leroy, [_The Formal Verification of Compilers_](https://xavierleroy.org/courses/DSSS-2017/slides.pdf), lecture slides, DeepSpec Summer School, 2017. Forward simulation diagrams, backward simulation from determinism, and well-founded measures for stuttering.
* Xavier Leroy, “Formal verification of a realistic compiler”, _Communications of the ACM_ 52(7), 2009, pages 107–115. The CompCert C compiler's multi-pass simulation architecture and its memory model.
* Tobias Nipkow and Gerwin Klein, [_Concrete Semantics with Isabelle/HOL_](https://concrete-semantics.org/), Springer, 2014, Chapters 7–8. Small-step machine semantics and compiler correctness proofs.
* JAX documentation, [_`jax.eval_shape`_](https://docs.jax.dev/en/latest/_autosummary/jax.eval_shape.html). Abstract shape and dtype inference over traced array programs without running device computations.

# Exercises
%%%
tag := "ch10-exercises"
number := false
%%%

The exercises build the simulation diagram for $`E`, prove the literal and transpose cases of forward simulation directly, and construct a second nondeterministic counterexample to backward simulation.

:::table +header
*
  * ID
  * Starter
  * Check command
*
  * C10-DIAGRAM
  * `exercises/10/C10-DIAGRAM.lean`
  * `python3 check_exercise.py C10-DIAGRAM MyC10Diagram.lean`
*
  * C10-LIT
  * `exercises/10/C10-LIT.lean`
  * `python3 check_exercise.py C10-LIT MyC10Lit.lean`
*
  * C10-BACK
  * `exercises/10/C10-BACK.lean`
  * `python3 check_exercise.py C10-BACK MyC10Back.lean`
:::

## C10-DIAGRAM · Completing the simulation diagram for $`E` ★
%%%
tag := "C10-DIAGRAM"
%%%

Fill in the two target states `diagramStateA` and `diagramStateD` for running $`G(E)++[\mathrm{transpose}]` on starting stack $`[D]` under $`ρ_A` and $`ρ_D`. Prove that each satisfies `Matches [.transpose] [D]` (`diagramMatchA` and `diagramMatchD`), and construct the explicit five-step `MStar` chain for `diagramStepsA` using the constructors of `MStep` and `MStar`.

```
cp -n exercises/10/C10-DIAGRAM.lean MyC10Diagram.lean
python3 check_exercise.py C10-DIAGRAM MyC10Diagram.lean
```

Hint: Use `Chapter02.addMatrices_ok Chapter04.A Chapter04.B rfl rfl` for the addition step, and rewrite the twice-transposed sum with `Chapter01.transpose_twice`.

[Solution ↓](chapter-10/index.html#sol-C10-DIAGRAM)

## C10-LIT · Literal and transpose cases of forward simulation ★★
%%%
tag := "C10-LIT"
%%%

Prove `forwardLit`, `forwardTransOk` and `forwardTransError` directly from `MStar`, `MStep` and `Matches`, without calling `Chapter10.forward`. Each theorem isolates one branch of Theorem 10.2 so you can practice unpacking `ih`, substituting `Matches`, and regrouping `compile (.trans e) ++ k` with `List.append_assoc`.

```
cp -n exercises/10/C10-LIT.lean MyC10Lit.lean
python3 check_exercise.py C10-LIT MyC10Lit.lean
```

Hint: In `forwardTransOk` and `forwardTransError`, instantiate `ih` with continuation `.transpose :: k` and stack `s`.

[Solution ↓](chapter-10/index.html#sol-C10-LIT)

## C10-BACK · Breaking backward simulation on `load` ★★
%%%
tag := "C10-BACK"
%%%

The starter file defines `NdStep`, which extends `MStep` with one nondeterministic rule `wrongLoad` that allows `.load x` to push `D` instead of `ρ x`. Prove three facts: `ndReachWrong` (under $`ρ_A`, `compile (.var "x")` reaches the final state `.run [] [D]`), `ndBackwardFails` (no source derivation for `.var "x"` under $`ρ_A` matches `.run [] [D]`), and `ndForward` (forward simulation still holds for `NdStar`).

```
cp -n exercises/10/C10-BACK.lean MyC10Back.lean
python3 check_exercise.py C10-BACK MyC10Back.lean
```

Hint: For `ndBackwardFails`, invert `Evaluates`, extract `D = Chapter04.A` by `injection`, and compare `Matrix.rows` with `decide`. For `ndForward`, combine `Chapter10.forward` with `liftStar`.

[Solution ↓](chapter-10/index.html#sol-C10-BACK)

# Homework
%%%
tag := "ch10-homework"
number := false
%%%

C10-PIPE assembles the end-to-end compiler chain and its unique final-state corollary from Chapters 3, 5, 8, 9 and Theorem 10.2. C10-SCALE closes the scalar-multiplication thread that began in Chapter 1 by proving forward simulation for scaled expressions.

:::table +header
*
  * ID
  * Starter
  * Check command
*
  * C10-PIPE
  * `exercises/10/C10-PIPE.lean`
  * `python3 check_exercise.py C10-PIPE MyC10Pipe.lean`
*
  * C10-SCALE
  * `exercises/10/C10-SCALE.lean`
  * `python3 check_exercise.py C10-SCALE MyC10Scale.lean`
:::

## C10-PIPE · Assembling the theorem chain ★★★
%%%
tag := "C10-PIPE"
%%%

Prove `compilerChain` directly from `Chapter08.safety`, `Chapter08.opt_hasShape`, `Chapter05.opt_equiv`, `Chapter03.eval_has_derivation` and `Chapter10.forward` (do not call `Chapter10.pipeline`). Then prove `compilerChainFinal`: when $`k=[]`, any completed execution of `compile (opt e)` from a checked expression must end at `.run [] (m :: s)` with `eval ρ e = .ok m` and `shape m = sh`.

```
cp -n exercises/10/C10-PIPE.lean MyC10Pipe.lean
python3 check_exercise.py C10-PIPE MyC10Pipe.lean
```

Hint: For `compilerChainFinal`, instantiate `compilerChain` with `k = []`, strip `++ []` using `List.append_nil`, and apply `MStar.final_unique`.

[Solution ↓](chapter-10/index.html#sol-C10-PIPE)

## C10-SCALE · Forward simulation for scalar multiplication ★★★
%%%
tag := "C10-SCALE"
%%%

Using `scompile` from [C07-SCALE](chapter-07/index.html#C07-SCALE) and `ScaleStep` from [C09-SCALE](chapter-09/index.html#C09-SCALE), prove `sforward`: every derivation in `SEvaluates` (from the [Chapter 3 Homework](chapter-03/index.html#ch03-homework)) yields a `ScaleStar` chain ending in a state that satisfies `ScaleMatches`. All ten rules of `SEvaluates` — the eight base rules plus `scaleOk` and `scaleError` — must be handled by rule induction generalizing `k` and `s`.

```
cp -n exercises/10/C10-SCALE.lean MyC10Scale.lean
python3 check_exercise.py C10-SCALE MyC10Scale.lean
```

Hint: Wrap single base instructions using `.baseOk (.push m [] s)`, `.baseOk (.load x [] s)`, `.baseOk (.trans [] m s)`, `.baseOk (.addOk ...)` and `.baseError (.addError ...)`. The `scaleOk` and `scaleError` cases mirror `transOk` and `transError` with continuation `.scale a :: k`.

[Solution ↓](chapter-10/index.html#sol-C10-SCALE)

# Solutions
%%%
tag := "ch10-solutions"
number := false
%%%

Each code block goes after the imports and opens of its corresponding starting file.

## C10-DIAGRAM
%%%
tag := "sol-C10-DIAGRAM"
%%%

Under $`ρ_A`, `compile bigE` runs five steps (`load`, `push`, `add`, `transpose`, `transpose`), stops with `[.transpose]` still pending and `[S, D]` on the stack, and simplifies `τ(τ(S))` back to `S` via `transpose_twice`. Under $`ρ_D`, the third step fails with `dDB`.

```lean -keep
def diagramStateA : State := .run [.transpose] [S, D]

def diagramStateD : State := .fail (.eval dDB)

theorem diagramMatchA : Matches [.transpose] [D] (.ok S) diagramStateA := rfl

theorem diagramMatchD : Matches [.transpose] [D] (.error dDB) diagramStateD := rfl

theorem diagramStepsA :
    MStar ρA (.run (compile bigE ++ [.transpose]) [D]) diagramStateA := by
  have h : MStar ρA
      (.run (compile bigE ++ [.transpose]) [D])
      (.run [.transpose] [Chapter01.transpose (Chapter01.transpose S), D]) :=
    .step (.load "x"
        [.push Chapter04.B, .add, .transpose, .transpose, .transpose] [D])
      (.step (.push Chapter04.B
          [.add, .transpose, .transpose, .transpose] [Chapter04.A, D])
        (.step (.addOk (Chapter02.addMatrices_ok Chapter04.A Chapter04.B rfl rfl))
          (.step (.trans [.transpose, .transpose] S [D])
            (.step (.trans [.transpose] (Chapter01.transpose S) [D])
              (.refl (.run [.transpose]
                [Chapter01.transpose (Chapter01.transpose S), D]))))))
  rw [Chapter01.transpose_twice] at h
  exact h
```

## C10-LIT
%%%
tag := "sol-C10-LIT"
%%%

A literal takes one `push` step. For a transpose, the child runs with `.transpose :: k` ahead of `k`. When the child succeeds, substituting `hm` exposes the stack `m :: s` so one `trans` step finishes; when the child fails, the same failure state already matches.

```lean -keep
theorem forwardLit (ρ : Env) (m : Matrix) (k : List Instr) (s : Stack) :
    ∃ σ, MStar ρ (.run (compile (.lit m) ++ k) s) σ ∧ Matches k s (.ok m) σ :=
  ⟨.run k (m :: s), .step (.push m k s) (.refl (.run k (m :: s))), rfl⟩

theorem forwardTransOk {ρ : Env} {e : Expr} {m : Matrix}
    (k : List Instr) (s : Stack)
    (ih : ∀ k' s', ∃ σ, MStar ρ (.run (compile e ++ k') s') σ ∧
      Matches k' s' (.ok m) σ) :
    ∃ σ, MStar ρ (.run (compile (.trans e) ++ k) s) σ ∧
      Matches k s (.ok (transpose m)) σ := by
  obtain ⟨σ, hσ, hm⟩ := ih (.transpose :: k) s
  subst hm
  refine ⟨.run k (transpose m :: s), ?_, rfl⟩
  simp only [compile, List.append_assoc, List.cons_append, List.nil_append]
  exact MStar.trans hσ (.step (.trans k m s) (.refl (.run k (transpose m :: s))))

theorem forwardTransError {ρ : Env} {e : Expr} {d : EvalError}
    (k : List Instr) (s : Stack)
    (ih : ∀ k' s', ∃ σ, MStar ρ (.run (compile e ++ k') s') σ ∧
      Matches k' s' (.error d) σ) :
    ∃ σ, MStar ρ (.run (compile (.trans e) ++ k) s) σ ∧
      Matches k s (.error d) σ := by
  obtain ⟨σ, hσ, hm⟩ := ih (.transpose :: k) s
  refine ⟨σ, ?_, hm⟩
  simpa [compile, List.append_assoc] using hσ
```

## C10-BACK
%%%
tag := "sol-C10-BACK"
%%%

One `wrongLoad` step reaches `.run [] [D]`, while `Evaluates ρA (.var "x") R` fixes `R = .ok A`. Comparing row counts (`3 ≠ 2`) rules out `D = A`. Lifting every `MStar` chain preserves forward simulation.

```lean -keep
inductive NdStep (ρ : Env) : State → State → Prop where
  | base {σ τ : State} : MStep ρ σ τ → NdStep ρ σ τ
  | wrongLoad (x : String) (c : List Instr) (s : Stack) :
      NdStep ρ (.run (.load x :: c) s) (.run c (D :: s))

inductive NdStar (ρ : Env) : State → State → Prop where
  | refl (σ : State) : NdStar ρ σ σ
  | step {σ₁ σ₂ σ₃ : State} :
      NdStep ρ σ₁ σ₂ → NdStar ρ σ₂ σ₃ → NdStar ρ σ₁ σ₃

theorem liftStar {ρ : Env} {σ₁ σ₂ : State} (h : MStar ρ σ₁ σ₂) :
    NdStar ρ σ₁ σ₂ := by
  induction h with
  | refl σ => exact .refl σ
  | step hs _ ih => exact .step (.base hs) ih

theorem ndReachWrong : NdStar ρA (.run (compile (.var "x")) []) (.run [] [D]) :=
  .step (.wrongLoad "x" [] []) (.refl (.run [] [D]))

theorem ndBackwardFails :
    ¬ ∃ R, Evaluates ρA (.var "x") R ∧ Matches [] [] R (.run [] [D]) := by
  intro ⟨R, hderiv, hmatch⟩
  cases hderiv
  simp only [Matches] at hmatch
  have hda : D = Chapter04.A := by
    injection hmatch with _ hs
    injection hs
  have hrows := congrArg Chapter01.Matrix.rows hda
  revert hrows
  decide

theorem ndForward {ρ : Env} {e : Expr} {R : Result}
    (h : Evaluates ρ e R) (k : List Instr) (s : Stack) :
    ∃ σ, NdStar ρ (.run (compile e ++ k) s) σ ∧ Matches k s R σ := by
  obtain ⟨σ, hσ, hm⟩ := Chapter10.forward h k s
  exact ⟨σ, liftStar hσ, hm⟩
```

## C10-PIPE
%%%
tag := "sol-C10-PIPE"
%%%

`compilerChain` chains `opt_hasShape`, `safety`, `opt_equiv`, `eval_has_derivation` and `forward`. Setting `k = []` and applying `MStar.final_unique` pins down every completed execution of the optimized code.

```lean -keep
theorem compilerChain {Γ : ShapeEnv} {ρ : Env} {e : Expr} {sh : Shape}
    (hfit : Fits Γ ρ) (h : HasShape Γ e sh) (k : List Instr) (s : Stack) :
    ∃ m, eval ρ e = .ok m ∧ shape m = sh ∧
      MStar ρ (.run (compile (opt e) ++ k) s) (.run k (m :: s)) := by
  obtain ⟨m, hm, hs⟩ := Chapter08.safety hfit (Chapter08.opt_hasShape h)
  have hsrc : eval ρ e = .ok m := (Chapter05.opt_equiv e ρ).symm.trans hm
  have hderiv := hm ▸ Chapter03.eval_has_derivation ρ (opt e)
  obtain ⟨σ, hσ, hmatch⟩ := Chapter10.forward hderiv k s
  simp only [Chapter10.Matches] at hmatch
  subst hmatch
  exact ⟨m, hsrc, hs, hσ⟩

theorem compilerChainFinal {Γ : ShapeEnv} {ρ : Env} {e : Expr} {sh : Shape}
    {s : Stack} {σ : State}
    (hfit : Fits Γ ρ) (h : HasShape Γ e sh)
    (hrun : MStar ρ (.run (compile (opt e)) s) σ) (hf : Final σ) :
    ∃ m, eval ρ e = .ok m ∧ shape m = sh ∧ σ = .run [] (m :: s) := by
  obtain ⟨m, hsrc, hs, hsteps⟩ := compilerChain hfit h [] s
  rw [List.append_nil] at hsteps
  have heq := MStar.final_unique hrun hsteps hf trivial
  exact ⟨m, hsrc, hs, heq⟩
```

## C10-SCALE
%%%
tag := "sol-C10-SCALE"
%%%

Every base instruction runs through `ScaleStep.baseOk` or `ScaleStep.baseError` with a single-instruction `MStep` premise. The two new cases `scaleOk` and `scaleError` follow the exact template of `transOk` and `transError`, passing `.scale a :: k` as the child's continuation.

```lean -keep
def scompile : SExpr → List ScaleInstr
  | .lit m => [.base (.push m)]
  | .var x => [.base (.load x)]
  | .trans e => scompile e ++ [.base .transpose]
  | .add l r => scompile l ++ scompile r ++ [.base .add]
  | .scale a e => scompile e ++ [.scale a]

inductive ScaleState where
  | run (code : List ScaleInstr) (stack : Stack)
  | fail (err : VMError)

inductive ScaleStep (ρ : Env) : ScaleState → ScaleState → Prop where
  | baseOk {i : Instr} {c : List ScaleInstr} {s t : Stack} :
      MStep ρ (.run [i] s) (.run [] t) →
      ScaleStep ρ (.run (.base i :: c) s) (.run c t)
  | baseError {i : Instr} {c : List ScaleInstr} {s : Stack} {err : VMError} :
      MStep ρ (.run [i] s) (.fail err) →
      ScaleStep ρ (.run (.base i :: c) s) (.fail err)
  | scale (a : Int) (c : List ScaleInstr) (m : Matrix) (s : Stack) :
      ScaleStep ρ (.run (.scale a :: c) (m :: s)) (.run c (scaleMatrix a m :: s))
  | scaleUnderflow (a : Int) (c : List ScaleInstr) :
      ScaleStep ρ (.run (.scale a :: c) []) (.fail (.stackUnderflow 1))

inductive ScaleStar (ρ : Env) : ScaleState → ScaleState → Prop where
  | refl (σ : ScaleState) : ScaleStar ρ σ σ
  | step {σ₁ σ₂ σ₃ : ScaleState} :
      ScaleStep ρ σ₁ σ₂ → ScaleStar ρ σ₂ σ₃ → ScaleStar ρ σ₁ σ₃

theorem ScaleStar.trans {ρ : Env} {σ₁ σ₂ σ₃ : ScaleState}
    (h₁ : ScaleStar ρ σ₁ σ₂) (h₂ : ScaleStar ρ σ₂ σ₃) : ScaleStar ρ σ₁ σ₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

def ScaleMatches (k : List ScaleInstr) (s : Stack) : Result → ScaleState → Prop
  | .ok m, σ => σ = .run k (m :: s)
  | .error d, σ => σ = .fail (.eval d)

theorem sforward {ρ : Env} {e : SExpr} {R : Result}
    (h : SEvaluates ρ e R) (k : List ScaleInstr) (s : Stack) :
    ∃ σ, ScaleStar ρ (.run (scompile e ++ k) s) σ ∧ ScaleMatches k s R σ := by
  induction h generalizing k s with
  | lit m =>
    exact ⟨.run k (m :: s),
      .step (.baseOk (.push m [] s)) (.refl (.run k (m :: s))), rfl⟩
  | var x =>
    exact ⟨.run k (ρ x :: s),
      .step (.baseOk (.load x [] s)) (.refl (.run k (ρ x :: s))), rfl⟩
  | @transOk _ m _ ih =>
    obtain ⟨σ, hσ, hm⟩ := ih (.base .transpose :: k) s
    subst hm
    refine ⟨.run k (Chapter01.transpose m :: s), ?_, rfl⟩
    simp only [scompile, List.append_assoc, List.cons_append, List.nil_append]
    exact ScaleStar.trans hσ
      (.step (.baseOk (.trans [] m s))
        (.refl (.run k (Chapter01.transpose m :: s))))
  | transError _ ih =>
    obtain ⟨σ, hσ, hm⟩ := ih (.base .transpose :: k) s
    refine ⟨σ, ?_, hm⟩
    simpa [scompile, List.append_assoc] using hσ
  | addLeftError r _ ih =>
    obtain ⟨σ, hσ, hm⟩ := ih (scompile r ++ .base .add :: k) s
    refine ⟨σ, ?_, hm⟩
    simpa [scompile, List.append_assoc] using hσ
  | @addRightError _ r a _ _ _ ihl ihr =>
    obtain ⟨σl, hl, hml⟩ := ihl (scompile r ++ .base .add :: k) s
    obtain ⟨σr, hr, hmr⟩ := ihr (.base .add :: k) (a :: s)
    subst hml
    refine ⟨σr, ?_, hmr⟩
    simpa [scompile, List.append_assoc] using ScaleStar.trans hl hr
  | @addOk _ r a b _ _ hr hc ihl ihr =>
    obtain ⟨σl, hl, hml⟩ := ihl (scompile r ++ .base .add :: k) s
    obtain ⟨σr, hr', hmr⟩ := ihr (.base .add :: k) (a :: s)
    subst hml
    subst hmr
    refine ⟨.run k (Chapter02.sumMatrix a b hr hc :: s), ?_, rfl⟩
    have hstep := ScaleStar.trans hl (ScaleStar.trans hr'
      (.step (.baseOk (.addOk (Chapter02.addMatrices_ok a b hr hc)))
        (.refl (.run k (Chapter02.sumMatrix a b hr hc :: s)))))
    simpa [scompile, List.append_assoc] using hstep
  | @addMismatch _ r a b _ _ hne ihl ihr =>
    obtain ⟨σl, hl, hml⟩ := ihl (scompile r ++ .base .add :: k) s
    obtain ⟨σr, hr', hmr⟩ := ihr (.base .add :: k) (a :: s)
    subst hml
    subst hmr
    refine ⟨.fail (.eval (.shapeMismatch (Chapter01.shape a) (Chapter01.shape b))),
      ?_, rfl⟩
    have hstep := ScaleStar.trans hl (ScaleStar.trans hr'
      (.step (.baseError (.addError (Chapter02.addMatrices_mismatch a b hne)))
        (.refl (.fail (.eval
          (.shapeMismatch (Chapter01.shape a) (Chapter01.shape b)))))))
    simpa [scompile, List.append_assoc] using hstep
  | @scaleOk a _ m _ ih =>
    obtain ⟨σ, hσ, hm⟩ := ih (.scale a :: k) s
    subst hm
    refine ⟨.run k (scaleMatrix a m :: s), ?_, rfl⟩
    simp only [scompile, List.append_assoc, List.cons_append, List.nil_append]
    exact ScaleStar.trans hσ
      (.step (.scale a k m s) (.refl (.run k (scaleMatrix a m :: s))))
  | scaleError a _ ih =>
    obtain ⟨σ, hσ, hm⟩ := ih (.scale a :: k) s
    refine ⟨σ, ?_, hm⟩
    simpa [scompile, List.append_assoc] using hσ
```

```lean -show
end Chapter10
```
