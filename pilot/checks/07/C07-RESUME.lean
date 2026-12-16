import Chapter07
open Chapter01 (Matrix transpose)
open Chapter02 (Expr Env eval)
open Chapter04 (D ρA)
open Chapter05 (opt)
open Chapter06 (Instr Stack run Observation observeStack)
open Chapter07 (compile)

example (e : Expr) (k : List Instr) : buggy e k = compile (opt e) ++ [.transpose] := rfl

example : buggyResult = observeStack (run ρA (compile (opt (.lit D)) ++ [.transpose]) []) := by
  first
  | decide
  | fail "buggyResult: run exactly the instruction list that buggy returns."

example :
    expectedResult =
      observeStack (run ρA (compile (opt (.lit D)) ++ (.transpose :: [.add])) []) := by
  first
  | decide
  | fail "expectedResult: run the folded code, the transpose and then every instruction of k."

example : observeStack (run ρA (buggy (.lit D) [.add]) []) = buggyResult := buggy_result

example :
    observeStack (run ρA (compile (opt (.lit D)) ++ (.transpose :: [.add])) []) =
      expectedResult :=
  expected_result

example : buggy (.lit D) [.add] ≠ compile (opt (.lit D)) ++ (.transpose :: [.add]) :=
  buggy_code_differs

example (e : Expr) (k : List Instr) :
    program e k = compile (opt e) ++ ([.transpose] ++ k) :=
  program_code e k

example (ρ : Env) (e : Expr) (m : Matrix) (h : eval ρ e = .ok m)
    (s : Stack) (k : List Instr) :
    run ρ (program e k) s = run ρ k (transpose m :: s) :=
  resume ρ e m h s k

#print axioms buggyResult
#print axioms expectedResult
#print axioms buggy_result
#print axioms expected_result
#print axioms buggy_code_differs
#print axioms program
#print axioms program_code
#print axioms resume
