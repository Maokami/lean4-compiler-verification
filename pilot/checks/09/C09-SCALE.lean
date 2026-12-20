import Chapter09

open Chapter01 (Matrix scaleMatrix)
open Chapter02 (Env)
open Chapter06 (ScaleInstr Stack VMError stepScale)

example {ρ : Env} {a : Int} {c : List ScaleInstr} {s : Stack} {σ : ScaleState} :
    ScaleStep ρ (.run (.scale a :: c) s) σ ↔
      match stepScale ρ (.scale a) s with
      | .ok t => σ = .run c t
      | .error err => σ = .fail err := scaleStepIff

example (ρ : Env) (c : List ScaleInstr) (m : Matrix) (rest : Stack) :
    ScaleStep ρ (.run (.scale 0 :: c) (m :: rest)) (.run c (scaleMatrix 0 m :: rest)) :=
  ScaleStep.scale 0 c m rest

example (ρ : Env) (c : List ScaleInstr) :
    ScaleStep ρ (.run (.scale 0 :: c) []) (.fail (.stackUnderflow 1)) :=
  ScaleStep.scaleUnderflow 0 c

#print axioms scaleStepIff
