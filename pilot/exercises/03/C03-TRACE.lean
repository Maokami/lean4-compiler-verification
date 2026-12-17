import Chapter03

open Chapter02
open Chapter03

def practiceTree : Expr := .trans (.add (.var "x") (.var "y"))

-- 손으로 구한 관찰 · The observation you computed by hand
def traceOkAnswer : Observation := sorry

theorem trace_ok :
    observe (inputs A A) practiceTree = traceOkAnswer := sorry

theorem trace_failure :
    Evaluates (inputs D A) practiceTree (.error (.shapeMismatch (3, 1) (2, 3))) := sorry
