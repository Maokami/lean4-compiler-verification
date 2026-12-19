import Chapter08
open Chapter01 (shape)
open Chapter02 (Expr Env evalRight)
open Chapter08 (Shape ShapeEnv HasShape Fits)

example {Γ : ShapeEnv} {ρ : Env} {e : Expr} {s : Shape}
    (hfit : Fits Γ ρ) (h : HasShape Γ e s) :
    ∃ m, evalRight ρ e = .ok m ∧ shape m = s :=
  safe_right hfit h

#print axioms safe_right
