import Chapter03

open Chapter02 (Expr)
open Chapter03

def wrapVars : Expr → Expr
  | .lit m => .lit m
  | .var x => .trans (.trans (.var x))
  | .trans e => .trans (wrapVars e)
  | .add l r => .add (wrapVars l) (wrapVars r)

-- 주어진 보조정리 · Given lemmas
theorem steps_trans_congr {u v : Expr} (h : Steps u v) :
    Steps (.trans u) (.trans v) := by
  induction h with
  | refl _ => exact .refl _
  | step r _ ih => exact .step (.inT r) ih

theorem steps_add_congr {l l' r r' : Expr} (hl : Steps l l') (hr : Steps r r') :
    Steps (.add l r) (.add l' r') := by
  induction hl with
  | refl l =>
    induction hr with
    | refl _ => exact .refl _
    | step s _ ih => exact .step (.inR l s) ih
  | step s _ ih => exact .step (.inL r s) ih

-- (4a)
theorem wrap_steps (e : Expr) : Steps (wrapVars e) e := sorry

-- (4b)
theorem wrap_equiv (e : Expr) : wrapVars e ≈ e := (wrap_steps e).sound
