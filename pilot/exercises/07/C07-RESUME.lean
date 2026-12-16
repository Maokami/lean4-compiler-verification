import Chapter07

open Chapter01 (Matrix transpose)
open Chapter02 (Expr Env eval)
open Chapter04 (D ρA)
open Chapter05 (opt)
open Chapter06 (Instr Stack run Observation observeStack)
open Chapter07 (compile optimized_after)

def buggy (e : Expr) (_k : List Instr) : List Instr :=
  compile (opt e) ++ [.transpose]

-- buggy의 실제 결과 · what buggy returns
def buggyResult : Observation := sorry

-- k까지 실행했을 때의 기대 결과 · the expected result when k runs too
def expectedResult : Observation := sorry

theorem buggy_result :
    observeStack (run ρA (buggy (.lit D) [.add]) []) = buggyResult := sorry

theorem expected_result :
    observeStack (run ρA (compile (opt (.lit D)) ++ (.transpose :: [.add])) []) =
      expectedResult := sorry

theorem buggy_code_differs :
    buggy (.lit D) [.add] ≠ compile (opt (.lit D)) ++ (.transpose :: [.add]) := sorry

-- 고칠 정의 · the definition to repair
def program (e : Expr) (k : List Instr) : List Instr :=
  sorry

theorem program_code (e : Expr) (k : List Instr) :
    program e k = compile (opt e) ++ ([.transpose] ++ k) := sorry

theorem resume (ρ : Env) (e : Expr) (m : Matrix) (h : eval ρ e = .ok m)
    (s : Stack) (k : List Instr) :
    run ρ (program e k) s = run ρ k (transpose m :: s) := sorry
