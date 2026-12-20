import Chapter10

open Chapter01 (Matrix scaleMatrix)
open Chapter02 (Env Result SExpr)
open Chapter03 (SEvaluates)
open Chapter06 (Instr Stack VMError ScaleInstr)
open Chapter09 (MStep)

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
  sorry
