import Redesign04.Core
import Redesign01.Core

namespace Redesign04

open Chapter02 (Env)
open Redesign01 (scaleMatrix)

/-- The homework machine extends the chapter's instructions with scalar multiplication. -/
inductive ScaleInstr where
  | base (instr : Instr)
  | scale (factor : Int)

/-- Execute a base instruction or scale the single matrix at the top of the stack. -/
def stepScale (ρ : Env) : ScaleInstr → Stack → Except VMError Stack
  | .base instr, stack => step ρ instr stack
  | .scale a, m :: rest => .ok (scaleMatrix a m :: rest)
  | .scale _, [] => .error (.stackUnderflow 1)

/-- Execute a finite sequence in the extended machine, stopping at the first error. -/
def runScale (ρ : Env) : List ScaleInstr → Stack → Except VMError Stack
  | [], stack => .ok stack
  | instr :: code, stack => do
    let next ← stepScale ρ instr stack
    runScale ρ code next

end Redesign04
