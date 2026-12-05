import Chapter03.Core
import Chapter01.Start

open Chapter01 (transpose transpose_twice)
open Chapter02 (Expr eval Env)
open Chapter03 (wrapVariables)

theorem eval_wrap (ρ : Env) (e : Expr) : eval ρ (wrapVariables e) = eval ρ e := by
  induction e with
  | lit m => rfl
  | var name =>
    change Except.ok (transpose (transpose (ρ name))) = Except.ok (ρ name)
    rw [transpose_twice]
  | trans child ih =>
    simp only [wrapVariables, eval]
    rw [ih]
  | add left right ihLeft ihRight =>
    simp only [wrapVariables, eval]
    rw [ihLeft, ihRight]
