import Chapter02.Core

namespace Chapter03

open Chapter02 (Expr)

def rebuild : Expr → Expr
  | .lit m => .lit m
  | .var name => .var name
  | .trans e => .trans (rebuild e)
  | .add l r => .add (rebuild l) (rebuild r)

def wrapVariables : Expr → Expr
  | .lit m => .lit m
  | .var name => .trans (.trans (.var name))
  | .trans e => .trans (wrapVariables e)
  | .add l r => .add (wrapVariables l) (wrapVariables r)

end Chapter03
