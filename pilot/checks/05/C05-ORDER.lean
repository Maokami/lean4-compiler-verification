import Chapter05
open Chapter03 (ρD sumExpr)
open Chapter04 (run Observation observeStack)
open Chapter05 (compile rightFirst)

example : leftFirstError = observeStack (run ρD (compile sumExpr) []) := by
  first
  | decide
  | fail "leftFirstError: draw the stack just before add in the code that compile generates; add reads the lower value as its left operand."

example : rightFirstError = observeStack (run ρD (rightFirst sumExpr) []) := by
  first
  | decide
  | fail "rightFirstError: draw the stack just before add in the code that rightFirst generates; which value lies lower?"

example : observeStack (run ρD (compile sumExpr) []) = leftFirstError := compile_order
example : observeStack (run ρD (rightFirst sumExpr) []) = rightFirstError :=
  rightFirst_order

#print axioms leftFirstError
#print axioms rightFirstError
#print axioms compile_order
#print axioms rightFirst_order
