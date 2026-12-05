namespace C01ProbeCheck

open Chapter01

private def rectangleExpected := view (transpose rectangle)
private def squareExpected := view (transpose square)

example : 0 < rectangle.rows ∧ 0 < rectangle.cols ∧
    shape (transpose rectangle) ≠ shape (fakeTranspose rectangle) := by
  first
  | decide
  | fail "rectangle: use nonempty axes and distinguish the candidates by shape."

example : shape (transpose square) = shape (fakeTranspose square) ∧
    toRows (transpose square) ≠ toRows (fakeTranspose square) := by
  first
  | decide
  | fail "square: keep the same shape and distinguish the candidates by their entries."

example : rectanglePrediction = rectangleExpected := by
  first
  | decide
  | fail "rectanglePrediction: check the shape and entry positions."

example : squarePrediction = squareExpected := by
  first
  | decide
  | fail "squarePrediction: check the shape and entry positions."

end C01ProbeCheck

#print axioms rectangle
#print axioms square
#print axioms rectanglePrediction
#print axioms squarePrediction
