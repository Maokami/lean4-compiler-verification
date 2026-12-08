import Chapter01

open Chapter01

-- C01-SCALE에서 완성한 확장 언어 · The language completed in C01-SCALE
namespace C01Zero

inductive SExpr where
  | lit (matrix : Matrix)
  | var (name : String)
  | trans (child : SExpr)
  | scale (a : Int) (child : SExpr)

def svalue (ρ : Env) : SExpr → Matrix
  | .lit m => m
  | .var x => ρ x
  | .trans e => transpose (svalue ρ e)
  | .scale a e => scaleMatrix a (svalue ρ e)

def zeroLit : SExpr := .lit ⟨1, 1, fun _ _ => 0⟩

-- 종이에서 두 모양을 먼저 구한다 · Find both shapes on paper first
def hw5a : Nat × Nat := sorry
def hw5b : Nat × Nat := sorry

theorem zero_shape : shape (svalue ρA (.scale 0 (.var "x"))) = hw5a := by
  sorry

theorem lit_shape : shape (svalue ρA zeroLit) = hw5b := by
  sorry

end C01Zero
