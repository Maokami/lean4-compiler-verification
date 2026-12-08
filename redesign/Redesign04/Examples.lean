import Redesign04.Core
import Redesign03.Examples

namespace Redesign04

open Chapter01 (Matrix transpose transpose_twice view)
open Chapter02 (Env observe)
open Redesign03 (A B D ρA ρD sumExpr bigE)

-- book:codes
def foldedCode : List Instr := [.load "x", .push B, .add]
def originalCode : List Instr := foldedCode ++ [.transpose, .transpose]
def shortCode : List Instr := [.load "x", .add]
-- book:end

def S : Matrix := ⟨2, 3, fun i j => A.entry i j + B.entry i j⟩

-- book:folded_runs
example (rest : Stack) : run ρA foldedCode rest = .ok (S :: rest) := rfl

example (rest : Stack) :
    run ρD foldedCode rest = .error (.eval (.shapeMismatch (3, 1) (2, 3))) := rfl

example : run ρA shortCode [] = .error (.stackUnderflow 2) := rfl
-- book:end

inductive Observation where
  | ok (stack : List ((Nat × Nat) × List (List Int)))
  | error (reason : VMError)
  deriving Repr, DecidableEq

def observeStack : Except VMError Stack → Observation
  | .ok stack => .ok (stack.map view)
  | .error err => .error err

#guard view S == ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard view (transpose S) == ((3, 2), [[-1, 2], [0, 3], [1, 4]])
#guard observe ρA bigE == .ok (view S)
#guard observe ρA sumExpr == .ok (view S)
#guard observe ρD bigE == .error (.shapeMismatch (3, 1) (2, 3))
#guard observe ρD sumExpr == .error (.shapeMismatch (3, 1) (2, 3))

-- book:original_runs
example (rest : Stack) : run ρA originalCode rest = .ok (S :: rest) := by
  have h : run ρA foldedCode rest = .ok (S :: rest) := rfl
  rw [originalCode, run_append, h]
  change Except.ok (transpose (transpose S) :: rest) = .ok (S :: rest)
  rw [transpose_twice]

example (rest : Stack) :
    run ρD originalCode rest = .error (.eval (.shapeMismatch (3, 1) (2, 3))) :=
  run_append_error ρD foldedCode [.transpose, .transpose] rest _ rfl
-- book:end

def reversedCode : List Instr := [.push B, .load "x", .add]

#guard observeStack (run ρA reversedCode []) == .ok [view S]
#guard observeStack (run ρD reversedCode []) == .error (.eval (.shapeMismatch (2, 3) (3, 1)))
#guard observeStack (run ρA [.add] [D, B, A]) == .error (.eval (.shapeMismatch (2, 3) (3, 1)))
#guard observeStack (run ρA [.add] [transpose S, D]) ==
  .error (.eval (.shapeMismatch (3, 1) (3, 2)))
#guard observeStack (run ρA foldedCode [D]) == .ok [view S, view D]
#guard observeStack (run ρA (foldedCode ++ [.transpose]) [D]) == .ok [view (transpose S), view D]
#guard observeStack (run ρA [.load "x", .push B, .transpose, .transpose, .add] []) == .ok [view S]

#guard observeStack (run ρA (foldedCode ++ [.add]) []) == .error (.stackUnderflow 2)
#guard observeStack (run ρD (foldedCode ++ [.add]) []) == .error (.eval (.shapeMismatch (3, 1) (2, 3)))
#guard observeStack (run ρA (foldedCode ++ [.add]) [D]) == .error (.eval (.shapeMismatch (3, 1) (2, 3)))
#guard observeStack (run ρA (foldedCode ++ [.add]) [B]) ==
  .ok [((2, 3), [[0, 1, 2], [3, 4, 5]])]

#guard observeStack (run ρA [] [D, A]) == .ok [view D, view A]
#guard observeStack (run ρA [.transpose] []) == .error (.stackUnderflow 1)
#guard observeStack (run ρA [.add] []) == .error (.stackUnderflow 2)
#guard observeStack (run ρA [.add, .push B] []) == .error (.stackUnderflow 2)
#guard observeStack (run ρA shortCode [B]) == .ok [view S]

-- book:fixed_stack_pitfall
example (ρ : Env) (first second : List Instr) (stack : Stack) :
    run ρ (first ++ second) stack =
      (run ρ first stack >>= run ρ second) := by
  induction first with
  | nil => rfl
  | cons instr code ih =>
    simp only [List.cons_append, run]
    cases step ρ instr stack with
    | error reason => rfl
    | ok next =>
      fail_if_success exact ih
      exact run_append ρ code second next
-- book:end

end Redesign04
