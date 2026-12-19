import Chapter08
open Chapter01 (Matrix shape)
open Chapter02 (Env SExpr seval)
open Chapter04 (B)
open Chapter08 (Shape ShapeEnv ΓA ΓD Fits)

example (Γ : ShapeEnv) (m : Matrix) : sshapeOf Γ (.lit m) = some (shape m) := rfl
example (Γ : ShapeEnv) (x : String) : sshapeOf Γ (.var x) = some (Γ x) := rfl
example (Γ : ShapeEnv) (e : SExpr) : sshapeOf Γ (.trans e) = (sshapeOf Γ e).map Prod.swap := rfl
example (Γ : ShapeEnv) (a : Int) (e : SExpr) : sshapeOf Γ (.scale a e) = sshapeOf Γ e := by
  first
  | rfl
  | fail "sshapeOf: scaleMatrix keeps the rows and the columns of its matrix."

example (Γ : ShapeEnv) (m : Matrix) : SHasShape Γ (.lit m) (shape m) := .lit m
example (Γ : ShapeEnv) (x : String) : SHasShape Γ (.var x) (Γ x) := .var x
example (Γ : ShapeEnv) (e : SExpr) (s : Shape) (h : SHasShape Γ e s) :
    SHasShape Γ (.trans e) s.swap := .trans h
example (Γ : ShapeEnv) (l r : SExpr) (s : Shape) (hl : SHasShape Γ l s) (hr : SHasShape Γ r s) :
    SHasShape Γ (.add l r) s := .add hl hr
example (Γ : ShapeEnv) (a : Int) (e : SExpr) (s : Shape) (h : SHasShape Γ e s) :
    SHasShape Γ (.scale a e) s := .scale a h

example : zeroScaled = .scale 0 (.add (.var "x") (.lit B)) := rfl

example : zeroScaledOnD = sshapeOf ΓD zeroScaled := by
  first
  | rfl
  | fail "zeroScaledOnD: the factor 0 does not change the shapes that the addition compares."

example {Γ : ShapeEnv} {ρ : Env} {e : SExpr} {s : Shape}
    (hfit : Fits Γ ρ) (h : SHasShape Γ e s) :
    ∃ m, seval ρ e = .ok m ∧ shape m = s :=
  ssafety hfit h

#print axioms sshapeOf
#print axioms ssafety
#print axioms zeroScaledOnD
