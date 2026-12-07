import Redesign01.Core
import Redesign02.Core

namespace Redesign02

open Chapter02 (Env Expr eval)

-- book:embed
def embed : Redesign01.Expr → Expr
  | .lit m => .lit m
  | .var x => .var x
  | .trans u => .trans (embed u)
-- book:end

-- book:eval_embed
theorem eval_embed (ρ : Env) (u : Redesign01.Expr) :
    eval ρ (embed u) = .ok (Redesign01.value ρ u) := by
  induction u with
  | lit m =>
    rw [Redesign01.value_lit]
    rfl
  | var x =>
    rw [Redesign01.value_var]
    rfl
  | trans u ih =>
    simp only [embed, eval_trans, ih, Redesign01.value_trans, Except.bind]
-- book:end

end Redesign02
