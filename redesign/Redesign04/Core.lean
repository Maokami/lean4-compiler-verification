import Chapter02.Core

namespace Redesign04

open Chapter01 (Matrix transpose)
open Chapter02 (Env EvalError addMatrices)

-- book:machine
inductive Instr where
  | load (name : String)
  | push (matrix : Matrix)
  | transpose
  | add

abbrev Stack := List Matrix

inductive VMError where
  | stackUnderflow (needed : Nat)
  | eval (reason : EvalError)
  deriving Repr, DecidableEq
-- book:end

-- book:step
def step (ρ : Env) : Instr → Stack → Except VMError Stack
  | .load name, stack => .ok (ρ name :: stack)
  | .push m, stack => .ok (m :: stack)
  | .transpose, m :: rest => .ok (transpose m :: rest)
  | .transpose, [] => .error (.stackUnderflow 1)
  | .add, right :: left :: rest => do
    let sum ← (addMatrices left right).mapError VMError.eval
    return sum :: rest
  | .add, _ => .error (.stackUnderflow 2)
-- book:end

-- book:run
def run (ρ : Env) : List Instr → Stack → Except VMError Stack
  | [], stack => .ok stack
  | instr :: code, stack => do
    let next ← step ρ instr stack
    run ρ code next
-- book:end

-- book:run_append
theorem run_append (ρ : Env) (first second : List Instr) (stack : Stack) :
    run ρ (first ++ second) stack =
      (run ρ first stack >>= run ρ second) := by
  induction first generalizing stack with
  | nil => rfl
  | cons instr code ih =>
    simp only [List.cons_append, run]
    cases step ρ instr stack with
    | error reason => rfl
    | ok next => exact ih next
-- book:end

-- book:run_append_error
theorem run_append_error (ρ : Env) (first second : List Instr)
    (stack : Stack) (err : VMError) (h : run ρ first stack = .error err) :
    run ρ (first ++ second) stack = .error err := by
  rw [run_append, h]
  rfl
-- book:end

end Redesign04
