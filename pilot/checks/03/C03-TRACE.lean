import Chapter03
namespace CheckC03Trace

open Chapter02
open Chapter03

example : practiceTree = .trans (.add (.var "x") (.var "y")) := by
  first
  | rfl
  | fail "practiceTree: keep the given tree T(x+y)."

example : traceOkAnswer = observe (inputs A A) (.trans (.add (.var "x") (.var "y"))) := by
  first
  | decide
  | fail "traceOkAnswer: compute the inner sum first, then transpose it; check the shape and each row."

example : observe (inputs A A) practiceTree = traceOkAnswer := trace_ok

example : Evaluates (inputs D A) (.trans (.add (.var "x") (.var "y")))
    (.error (.shapeMismatch (3, 1) (2, 3))) := trace_failure

end CheckC03Trace

#print axioms traceOkAnswer
#print axioms trace_ok
#print axioms trace_failure
