import ToyJaxBook.Core.Ch08
import ToyJaxBook.Core.Ch09

namespace Chapter10

open Chapter01 (shape transpose)
open Chapter02 (Expr Env Result sumMatrix eval addMatrices_ok addMatrices_mismatch S dDB)
open Chapter03 (Evaluates eval_has_derivation example_ok example_error)
open Chapter04 (D ρA ρD bigE)
open Chapter05 (opt opt_equiv)
open Chapter06 (Instr Stack run observeStack)
open Chapter07 (compile)
open Chapter08 (Shape ShapeEnv Fits HasShape fitsA bigE_shape safety opt_hasShape)
open Chapter09 (State MStar Final)

def Matches (k : List Instr) (s : Stack) : Result → State → Prop
  | .ok m, σ => σ = .run k (m :: s)
  | .error d, σ => σ = .fail (.eval d)

example : Matches [.transpose] [D] (.ok S) (.run [.transpose] [S, D]) := rfl

example : Matches [.transpose] [D] (.error dDB) (.fail (.eval dDB)) := rfl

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

#eval observeStack (run ρA (compile (opt bigE) ++ [.transpose]) [D])
#eval observeStack (run ρD (compile bigE ++ [.transpose]) [D])

#print axioms forward
#print axioms backward
#print axioms compiled_progress
#print axioms pipeline

end Chapter10
