inductive Mobile where
  | weight (mass : Nat)
  | fork (left right : Mobile)

def mirror : Mobile → Mobile
  | .weight n => .weight n
  | .fork l r => .fork (mirror r) (mirror l)

theorem mirrorMirror (m : Mobile) : mirror (mirror m) = m := by
  induction m with
  | weight n => rfl
  | fork l r hl hr => simp [mirror, hl, hr]
