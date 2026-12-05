import Chapter04.Complete

open Chapter01 (transpose)
open Chapter02 (Expr Env eval)
open Chapter04 (walk cancelPair walk_value)

def foldLiteral (child : Expr) : Expr := .trans child

theorem foldLiteral_value (ρ : Env) (e : Expr) :
    eval ρ (walk foldLiteral e) = eval ρ e := by
  done
