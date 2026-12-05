namespace C06Check

open Chapter01 (sample column)
open Chapter02 (inputs)
open Chapter05 (Stack run observeStack)
open Chapter06 (compile)

private def trial (s : Stack) :=
  observeStack (run (inputs sample column) (compile (.var "y") ++ [.add, .transpose]) s)

example : saved = trial [column, sample] := by
  first | decide | fail "saved: trace both instructions and the saved tail."
example : empty = trial [] := by
  first | decide | fail "empty: check the height at add."
example : wrongShape = trial [sample] := by
  first | decide | fail "wrongShape: check operand order."

end C06Check

#print axioms saved
#print axioms empty
#print axioms wrongShape
