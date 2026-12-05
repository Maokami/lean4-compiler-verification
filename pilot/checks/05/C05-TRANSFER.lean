namespace C05TransferCheck

open Chapter01 (Matrix sample column transpose view)
open Chapter02 (inputs)
open Chapter05 (Instr Observation run observeStack)

private def newRow : Matrix :=
  ⟨1, 3, fun _ j => Int.ofNat j.val - 1⟩

private def prepared : Observation :=
  .ok [view column, ((3, 1), [[-1], [0], [1]]), view sample, view column]

private def mismatchStack := [column, transpose sample, sample, column]
private def preparedMismatch : Observation := .ok (mismatchStack.map view)

private def combined : Observation := .ok [((3, 1), [[4], [2], [0]]), view sample]
private def transposed : Observation := .ok [((1, 3), [[1, 1, 1]]), view sample, view column]
private def suffixFailure : Observation := .error (.stackUnderflow 2)
private def prefixFailure : Observation := .error (.eval (.shapeMismatch (3, 2) (3, 1)))

private def isAdd : Instr → Bool
  | .add => true
  | _ => false

example : prepare.any isAdd = false := by
  first
  | decide
  | fail "prepare: leave all add instructions to combine."

example : observeStack (run (inputs newRow sample) prepare [sample, column]) = prepared := by
  first
  | decide
  | fail "prepare: check the two operands above the saved stack before add."

example : observeStack (run (inputs sample column) prepare [sample, column]) = preparedMismatch := by
  first
  | decide
  | fail "prepare: keep both operands and the saved stack even when the shapes differ."

example : observeStack (run (inputs (transpose column) sample) combine [column, column, sample]) =
    combined := by
  first
  | decide
  | fail "combine: check the sum and the saved stack."

example : observeStack (run (inputs sample column) combine mismatchStack) = prefixFailure := by
  first
  | decide
  | fail "combine: report the shape mismatch for the supplied operands."

example : observeStack
    (run (inputs newRow sample) ((prepare ++ combine) ++ [.transpose]) [sample, column]) =
    transposed := by
  first
  | decide
  | fail "prepare ++ combine: check what the suffix receives for a different input."

example : observeStack (run (inputs (transpose column) sample) ((prepare ++ combine) ++ [.add]) []) =
    suffixFailure := by
  first
  | decide
  | fail "prepare ++ combine: check what happens when only the suffix fails."

example : observeStack (run (inputs sample column) ((prepare ++ combine) ++ [.add]) []) =
    prefixFailure := by
  first
  | decide
  | fail "prepare ++ combine: check which failure reaches the caller."

end C05TransferCheck

#print axioms prepare
#print axioms combine
