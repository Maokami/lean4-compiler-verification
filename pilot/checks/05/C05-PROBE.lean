namespace C05ProbeCheck

open Chapter01 (sample column transpose)
open Chapter02 (inputs)
open Chapter05 (Instr run observeStack)

private def code : List Instr := [.load "y", .load "x", .transpose, .add]

example : shortPrediction = observeStack (run (inputs sample column) [.load "y", .add] []) := by
  first
  | decide
  | fail "shortPrediction: count the available operands at add."

example : mismatchPrediction = observeStack (run (inputs sample column) code []) := by
  first
  | decide
  | fail "mismatchPrediction: check the left and right shapes at add, in that order."

example : repairedPrediction = observeStack (run (inputs (transpose column) column) code []) := by
  first
  | decide
  | fail "repairedPrediction: check the final stack, including shape and entries."

end C05ProbeCheck

#print axioms shortPrediction
#print axioms mismatchPrediction
#print axioms repairedPrediction
