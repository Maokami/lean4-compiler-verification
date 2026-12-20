import Chapter10

open Chapter01 (Matrix scaleMatrix)
open Chapter02 (Env Result SExpr)
open Chapter03 (SEvaluates)
open Chapter06 (Instr Stack VMError ScaleInstr)
open Chapter09 (MStep)

example {ρ : Env} {i : Instr} {c : List ScaleInstr} {s t : Stack}
    (h : MStep ρ (.run [i] s) (.run [] t)) :
    ScaleStep ρ (.run (.base i :: c) s) (.run c t) :=
  ScaleStep.baseOk h

example {ρ : Env} {i : Instr} {c : List ScaleInstr} {s : Stack} {err : VMError}
    (h : MStep ρ (.run [i] s) (.fail err)) :
    ScaleStep ρ (.run (.base i :: c) s) (.fail err) :=
  ScaleStep.baseError h

example (ρ : Env) (a : Int) (c : List ScaleInstr) (m : Matrix) (s : Stack) :
    ScaleStep ρ (.run (.scale a :: c) (m :: s)) (.run c (scaleMatrix a m :: s)) :=
  ScaleStep.scale a c m s

example (ρ : Env) (a : Int) (c : List ScaleInstr) :
    ScaleStep ρ (.run (.scale a :: c) []) (.fail (.stackUnderflow 1)) :=
  ScaleStep.scaleUnderflow a c

example {ρ : Env} {e : SExpr} {R : Result}
    (h : SEvaluates ρ e R) (k : List ScaleInstr) (s : Stack) :
    ∃ σ, ScaleStar ρ (.run (scompile e ++ k) s) σ ∧ ScaleMatches k s R σ :=
  sforward h k s

#print axioms sforward
