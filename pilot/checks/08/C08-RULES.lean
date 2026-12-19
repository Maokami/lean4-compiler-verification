import Chapter08
open Chapter04 (B)
open Chapter07 (nested)
open Chapter08 (Shape ΓA ΓD HasShape)

example : HasShape ΓA nested (2, 3) := nested_shape
example : HasShape ΓA (.add (.trans (.var "x")) (.trans (.lit B))) (3, 2) := transSum_shape
example (s : Shape) : ¬ HasShape ΓD nested s := nested_no_shape s

#print axioms nested_shape
#print axioms transSum_shape
#print axioms nested_no_shape
