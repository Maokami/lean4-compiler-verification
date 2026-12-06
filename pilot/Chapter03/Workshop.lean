namespace Chapter03.Workshop

inductive Mobile where
  | weight (mass : Nat)
  | fork (left right : Mobile)

def mirror : Mobile → Mobile
  | .weight n => .weight n
  | .fork l r => .fork (mirror r) (mirror l)

abbrev MirrorInvolution :=
  ∀ (m : Mobile), mirror (mirror m) = m

example : mirror (.fork (.weight 1) (.fork (.weight 2) (.weight 3))) =
    .fork (.fork (.weight 3) (.weight 2)) (.weight 1) := rfl

end Chapter03.Workshop
