import Chapter09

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
  sorry
