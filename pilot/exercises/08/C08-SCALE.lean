import Chapter08

open Chapter01 (Matrix shape transpose scaleMatrix)
open Chapter02 (Env SExpr seval seval_scale sumMatrix addMatrices_ok)
open Chapter04 (B)
open Chapter08 (Shape ShapeEnv ΓA ΓD Fits)

def sshapeOf (Γ : ShapeEnv) : SExpr → Option Shape
  | .lit m => some (shape m)
  | .var x => some (Γ x)
  | .trans e => (sshapeOf Γ e).map Prod.swap
  | .add l r =>
    match sshapeOf Γ l, sshapeOf Γ r with
    | some p, some q => if p = q then some p else none
    | _, _ => none
  | .scale a e => sorry

inductive SHasShape (Γ : ShapeEnv) : SExpr → Shape → Prop where
  | lit (m : Matrix) : SHasShape Γ (.lit m) (shape m)
  | var (x : String) : SHasShape Γ (.var x) (Γ x)
  | trans {e : SExpr} {s : Shape} : SHasShape Γ e s → SHasShape Γ (.trans e) s.swap
  | add {l r : SExpr} {s : Shape} :
      SHasShape Γ l s → SHasShape Γ r s → SHasShape Γ (.add l r) s
  | scale (a : Int) {e : SExpr} {s : Shape} : SHasShape Γ e s → SHasShape Γ (.scale a e) s

theorem ssafety {Γ : ShapeEnv} {ρ : Env} {e : SExpr} {s : Shape}
    (hfit : Fits Γ ρ) (h : SHasShape Γ e s) :
    ∃ m, seval ρ e = .ok m ∧ shape m = s := sorry

def zeroScaled : SExpr := .scale 0 (.add (.var "x") (.lit B))

-- Γ_D에서 zeroScaled의 모양 · the shape of zeroScaled under Γ_D
def zeroScaledOnD : Option Shape := sorry
