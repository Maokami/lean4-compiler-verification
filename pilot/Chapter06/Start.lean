import Chapter06.Core

namespace Chapter06

open Chapter01 (sample column)
open Chapter02 (Expr inputs)
open Chapter05 (Instr run observeStack)

def competing : Expr :=
  .add (.add (.var "x") (.var "y")) (.add (.trans (.var "x")) (.var "y"))

def rightFirst : Expr → List Instr
  | .lit m => [.push m]
  | .var name => [.load name]
  | .trans e => rightFirst e ++ [.transpose]
  | .add l r => rightFirst r ++ rightFirst l ++ [.add]

-- book:race
#eval observeStack (run (inputs sample column) (compile competing ++ [.add]) [])
#eval observeStack (run (inputs sample column) (rightFirst competing ++ [.add]) [])
-- book:end

def doubled : Expr := .add (.trans (.trans (.var "y"))) (.lit column)

-- book:trace
#eval observeStack (run (inputs sample column)
  (compile (Chapter04.walk Chapter04.cancelPair doubled) ++ [.transpose]) [sample])
-- book:end

end Chapter06
