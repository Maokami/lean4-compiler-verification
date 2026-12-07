import Chapter06.Core

open Chapter01 (Matrix transpose)
open Chapter02 (Env Expr eval)
open Chapter04 (walk cancelPair)
open Chapter05 (Instr Stack run)
open Chapter06 (compile optimized_correct)

def program (e : Expr) (k : List Instr) : List Instr :=
  compile (walk cancelPair e) ++ .transpose :: k

theorem program_code (e : Expr) (k : List Instr) :
    program e k = compile (walk cancelPair e) ++ (.transpose :: k) := by
  rfl

theorem resume (ρ : Env) (e : Expr) (m : Matrix) (h : eval ρ e = .ok m)
    (s : Stack) (k : List Instr) :
    run ρ (program e k) s = run ρ k (transpose m :: s) := by
  rw [program_code, optimized_correct, h]
  rfl
