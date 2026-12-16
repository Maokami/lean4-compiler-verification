import Chapter03
namespace CheckC03Apply

open Chapter02 (Expr)

example : four = .trans (.trans (.trans (.trans (.var "x")))) := rfl
example : mixed = .add (.trans (.var "x")) (.trans (.lit Chapter03.B)) := rfl

example : ex1aAnswer = Chapter03.opt four := by
  first
  | rfl
  | fail "ex1aAnswer: opt folds the children first; apply cancelPair once per layer, from the inside out."

example : Chapter03.opt four = ex1aAnswer := ex1a
example : Chapter03.Steps four (.var "x") := ex1b
example : Chapter03.NoPair mixed := ex1c
example : Chapter03.opt mixed = mixed := ex1d

end CheckC03Apply

#print axioms ex1aAnswer
#print axioms ex1a
#print axioms ex1b
#print axioms ex1c
#print axioms ex1d
