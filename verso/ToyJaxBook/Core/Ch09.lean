import ToyJaxBook.Core.Ch07

namespace Chapter09

open Chapter01 (Matrix transpose)
open Chapter02 (Env EvalError addMatrices)
open Chapter04 (A B D ρA ρD bigE)
open Chapter05 (opt)
open Chapter06 (Instr Stack VMError step run S observeStack)
open Chapter07 (compile)

inductive State where
  | run (code : List Instr) (stack : Stack)
  | fail (err : VMError)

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

inductive MStar (ρ : Env) : State → State → Prop where
  | refl (σ : State) : MStar ρ σ σ
  | step {σ₁ σ₂ σ₃ : State} : MStep ρ σ₁ σ₂ → MStar ρ σ₂ σ₃ → MStar ρ σ₁ σ₃

theorem MStar.trans {ρ : Env} {σ₁ σ₂ σ₃ : State}
    (h₁ : MStar ρ σ₁ σ₂) (h₂ : MStar ρ σ₂ σ₃) : MStar ρ σ₁ σ₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

def Final : State → Prop
  | .run [] _ => True
  | .fail _ => True
  | .run (_ :: _) _ => False

theorem final_no_step {ρ : Env} {σ σ' : State} (hf : Final σ) : ¬ MStep ρ σ σ' := by
  intro h
  cases h <;> simp [Final] at hf

theorem MStep.deterministic {ρ : Env} {σ σ₁ σ₂ : State}
    (h₁ : MStep ρ σ σ₁) (h₂ : MStep ρ σ σ₂) : σ₁ = σ₂ := by
  cases h₁ <;> cases h₂ <;> simp_all [Nat.add_assoc, Nat.not_lt.mpr (Nat.le_add_left 2 _)]

example (a b : Matrix) (s : Stack) : ¬ (b :: a :: s).length < 2 := by
  simp only [List.length_cons]
  omega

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

example : MStar ρA (.run (compile (opt bigE)) [D]) (.run [] [S, D]) := by
  change MStar ρA (.run [.load "x", .push B, .add] [D]) (.run [] [S, D])
  exact .step (.load "x" [.push B, .add] [D])
    (.step (.push B [.add] [A, D]) (.step (.addOk rfl) (.refl (.run [] [S, D]))))

example : MStar ρD (.run (compile (opt bigE)) []) (.fail (.eval (.shapeMismatch (3, 1) (2, 3)))) := by
  change MStar ρD (.run [.load "x", .push B, .add] []) (.fail (.eval (.shapeMismatch (3, 1) (2, 3))))
  exact .step (.load "x" [.push B, .add] [])
    (.step (.push B [.add] [D])
      (.step (.addError rfl) (.refl (.fail (.eval (.shapeMismatch (3, 1) (2, 3)))))))

#eval observeStack (run ρA (compile (opt bigE)) [D])
#eval observeStack (run ρD (compile (opt bigE)) [])

#print axioms MStar.trans
#print axioms final_no_step
#print axioms MStep.deterministic
#print axioms MStar.final_unique
#print axioms mstep_iff_step
#print axioms run_ok_iff
#print axioms run_error_iff

end Chapter09
