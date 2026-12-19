import Chapter08

open Chapter04 (B)
open Chapter07 (nested)
open Chapter08 (Shape ΓA ΓD HasShape)

theorem nested_shape : HasShape ΓA nested (2, 3) := sorry

theorem transSum_shape :
    HasShape ΓA (.add (.trans (.var "x")) (.trans (.lit B))) (3, 2) := sorry

theorem nested_no_shape (s : Shape) : ¬ HasShape ΓD nested s := sorry
