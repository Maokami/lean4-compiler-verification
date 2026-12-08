import Chapter05

open Chapter03 (ρD sumExpr)
open Chapter04 (run Observation observeStack)
open Chapter05 (compile rightFirst)

-- compile의 결과 · the result of compile
def leftFirstError : Observation := sorry

-- rightFirst의 결과 · the result of rightFirst
def rightFirstError : Observation := sorry

theorem compile_order :
    observeStack (run ρD (compile sumExpr) []) = leftFirstError := sorry

theorem rightFirst_order :
    observeStack (run ρD (rightFirst sumExpr) []) = rightFirstError := sorry
