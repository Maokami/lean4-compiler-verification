import Chapter03.Core
import Chapter01.Start

open Chapter01 (transpose transpose_twice)
open Chapter02 (Expr eval Env)
open Chapter03 (wrapVariables)

theorem eval_wrap (ρ : Env) (e : Expr) : eval ρ (wrapVariables e) = eval ρ e := by
  done
