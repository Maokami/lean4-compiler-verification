import Chapter03.Workshop

open Chapter03.Workshop (Mobile mirror)

theorem mirrorMirror (m : Mobile) : mirror (mirror m) = m := by
  induction m with
  | weight n => rfl
  | fork l r hl hr => simp [mirror, hl, hr]
