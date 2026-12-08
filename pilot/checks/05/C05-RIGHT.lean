import Chapter05
open Chapter03 (B D ρA)
open Chapter04 (Stack run Observation observeStack)
open Chapter05 (compile nested)

example : beforeRight = observeStack (run ρA [.push B] [D]) := by
  first
  | decide
  | fail "beforeRight: run only the code of the left operand on the initial stack."

example : finalNested = observeStack (run ρA (compile nested) [D]) := by
  first
  | decide
  | fail "finalNested: run the whole generated code on the initial stack; what stays below the result?"

example : observeStack (run ρA [.push B] [D]) = beforeRight := right_start
example : observeStack (run ρA (compile nested) [D]) = finalNested := nested_final
example (s : Stack) : ∃ m, run ρA (compile nested) s = .ok (m :: s) :=
  nested_pushes_one s

#print axioms beforeRight
#print axioms finalNested
#print axioms right_start
#print axioms nested_final
#print axioms nested_pushes_one
