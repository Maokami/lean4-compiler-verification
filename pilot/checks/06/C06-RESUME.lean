open Chapter01 (Matrix transpose)
open Chapter02 (Env Expr eval)
open Chapter05 (Stack Instr run)

example (ρ : Env) (e : Expr) (m : Matrix) (h : eval ρ e = .ok m)
    (s : Stack) (k : List Instr) :
    run ρ (program e k) s = run ρ k (transpose m :: s) :=
  resume ρ e m h s k

theorem c06CheckedProgram (e : Expr) (k : List Instr) :
    program e k = Chapter06.compile (Chapter04.walk Chapter04.cancelPair e) ++ .transpose :: k := by
  first
  | exact program_code e k
  | solve | simp [program, List.append_assoc]
  | cases k <;> rfl
  | fail "program_code: prove the generated instruction list for every expression and suffix."

#print axioms program
#print axioms resume
#print axioms c06CheckedProgram
