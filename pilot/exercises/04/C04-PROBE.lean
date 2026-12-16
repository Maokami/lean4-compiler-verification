import Chapter03

open Chapter01 (Matrix)
open Chapter02 (Expr inputs observe Observation)
open Chapter03

def dupLeft : Expr → Expr
  | .add l _ => .add l l
  | e => e

def probeAdd : Expr := .add (.var "x") (.var "y")

def trial (y : Matrix) : Observation × Observation :=
  (observe (inputs A y) probeAdd, observe (inputs A y) (dupLeft probeAdd))

def valuesDiffer : Observation × Observation → Bool
  | (.ok (a, es), .ok (b, fs)) => a == b && es != fs
  | _ => false

def errorDisappears : Observation × Observation → Bool
  | (.error _, .ok _) => true
  | _ => false

-- (3a) 같은 모양, 다른 원소 · Same shape, different entries
def sameShapeY : Matrix := sorry

theorem ex3a : valuesDiffer (trial sameShapeY) = true := sorry

-- (3b) 원래 식의 오류가 사라진다 · The original error disappears
def badShapeY : Matrix := sorry

theorem ex3b : errorDisappears (trial badShapeY) = true := sorry
