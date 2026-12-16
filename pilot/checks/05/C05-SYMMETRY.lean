import Chapter03
namespace CheckC03Symmetry

open Chapter02 (Expr inputs observe)
open Chapter03 (badDrop distLeft distRight)

example : blindM.rows = blindM.cols := by
  first
  | decide
  | fail "blindM must be square."

example : sharpM.rows = sharpM.cols := by
  first
  | decide
  | fail "sharpM must be square, so that only its entries can differ."

example : observe (inputs blindM blindM) (badDrop (.var "x")) =
    observe (inputs blindM blindM) (.trans (.var "x")) := ex4a_blind
example : observe (inputs sharpM sharpM) (badDrop (.var "x")) ≠
    observe (inputs sharpM sharpM) (.trans (.var "x")) := ex4a_sharp
example : observe (inputs xs ys) distLeft ≠ observe (inputs xs ys) distRight := ex4b

end CheckC03Symmetry

#print axioms blindM
#print axioms sharpM
#print axioms ex4a_blind
#print axioms ex4a_sharp
#print axioms xs
#print axioms ys
#print axioms ex4b
