import Chapter06.Core

open Chapter01 (Matrix transpose)
open Chapter02 (Env Expr eval)
open Chapter04 (walk cancelPair)
open Chapter05 (Instr Stack run)
open Chapter06 (compile optimized_correct)

def program (e : Expr) (k : List Instr) : List Instr :=
  compile (walk cancelPair e) ++ [.transpose]

-- 선택 · Optional: supply your own proof of the instruction list equality.
-- theorem program_code (e : Expr) (k : List Instr) :
--     program e k = compile (walk cancelPair e) ++ (.transpose :: k) := by
--   ...

theorem resume (ρ : Env) (e : Expr) (m : Matrix) (h : eval ρ e = .ok m)
    (s : Stack) (k : List Instr) :
    run ρ (program e k) s = run ρ k (transpose m :: s) := by
  done
