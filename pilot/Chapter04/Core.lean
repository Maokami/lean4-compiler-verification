import Chapter02.Core

namespace Chapter04

open Chapter02 (Expr)

def walk (combine : Expr → Expr) : Expr → Expr
  | .lit m => .lit m
  | .var name => .var name
  | .trans e => combine (walk combine e)
  | .add l r => .add (walk combine l) (walk combine r)

def badDrop (child : Expr) : Expr := child

def probe : Expr := .trans (.var "x")

end Chapter04
