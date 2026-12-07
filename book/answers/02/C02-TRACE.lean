import Chapter02.Core

open Chapter02

def practiceTree : Expr := .trans (.add (.var "x") (.var "y"))

def traceA : List Observation :=
  [.ok ((3, 2), [[-4, 2], [-2, 4], [0, 6]]),
   .ok ((2, 3), [[-4, -2, 0], [2, 4, 6]]),
   .ok ((2, 3), [[-2, -1, 0], [1, 2, 3]]),
   .ok ((2, 3), [[-2, -1, 0], [1, 2, 3]])]

def traceB : List Observation :=
  [.error (.shapeMismatch (3, 1) (2, 3)),
   .error (.shapeMismatch (3, 1) (2, 3)),
   .ok ((3, 1), [[2], [1], [0]]),
   .ok ((2, 3), [[-2, -1, 0], [1, 2, 3]])]
