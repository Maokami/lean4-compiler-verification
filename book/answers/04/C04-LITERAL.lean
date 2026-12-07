import Chapter04.Complete

open Chapter01 (transpose)
open Chapter02 (Expr Env eval)
open Chapter04 (walk cancelPair walk_value)

def foldLiteral : Expr → Expr
  | .lit m => .lit (transpose m)
  | child => cancelPair child

theorem foldLiteral_value (ρ : Env) (e : Expr) :
    eval ρ (walk foldLiteral e) = eval ρ e := by
  apply walk_value
  intro child
  cases child with
  | lit m => rfl
  | var name => exact Chapter04.cancelPair_value ρ (.var name)
  | trans inner => exact Chapter04.cancelPair_value ρ (.trans inner)
  | add l r => exact Chapter04.cancelPair_value ρ (.add l r)
