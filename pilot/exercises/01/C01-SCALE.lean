import Chapter01

open Chapter01

-- 이 과제만의 확장 언어, 2장의 SExpr와 별개다 · This homework's own language, not Chapter 2's SExpr
namespace C01Scale

inductive SExpr where
  | lit (matrix : Matrix)
  | var (name : String)
  | trans (child : SExpr)
  | scale (a : Int) (child : SExpr)

-- 넷째 줄을 쓴다 · Write the fourth line
def svalue (ρ : Env) : SExpr → Matrix
  | .lit m => m
  | .var x => ρ x
  | .trans e => transpose (svalue ρ e)
  | .scale a e => sorry

end C01Scale
