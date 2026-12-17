import Chapter07
open Chapter04 (A D ρA ρD bigE)
open Chapter05 (opt)
open Chapter06 (Stack run Observation observeStack)
open Chapter07 (compile)

example (s : Stack) :
    trial s = observeStack (run ρA (compile (opt bigE) ++ [.add]) s) := rfl

example : savedA = trial [A] := by
  first
  | decide
  | fail "savedA: the continuation add reads the two top values of the stack that the generated code leaves."

example : savedNone = trial [] := by
  first
  | decide
  | fail "savedNone: what does the continuation add find on the stack when the saved stack is empty?"

example : savedD = trial [D] := by
  first
  | decide
  | fail "savedD: which value does the continuation add read as its left operand, and in which order does it report the shapes?"

example : trial [A] = savedA := predict_savedA
example : trial [] = savedNone := predict_savedNone
example : trial [D] = savedD := predict_savedD
example : trial [D] = observeStack (run ρD (compile (opt bigE) ++ [.add]) []) :=
  predict_same

#print axioms savedA
#print axioms savedNone
#print axioms savedD
#print axioms predict_savedA
#print axioms predict_savedNone
#print axioms predict_savedD
#print axioms predict_same
