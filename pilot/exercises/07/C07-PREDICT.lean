import Chapter07

open Chapter04 (A D ρA ρD bigE)
open Chapter05 (opt)
open Chapter06 (Stack run Observation observeStack)
open Chapter07 (compile)

def trial (s : Stack) : Observation :=
  observeStack (run ρA (compile (opt bigE) ++ [.add]) s)

-- 저장 스택 [A] · saved stack [A]
def savedA : Observation := sorry

-- 빈 저장 스택 · empty saved stack
def savedNone : Observation := sorry

-- 저장 스택 [D] · saved stack [D]
def savedD : Observation := sorry

theorem predict_savedA : trial [A] = savedA := sorry

theorem predict_savedNone : trial [] = savedNone := sorry

theorem predict_savedD : trial [D] = savedD := sorry

theorem predict_same :
    trial [D] = observeStack (run ρD (compile (opt bigE) ++ [.add]) []) := sorry
