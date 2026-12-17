import Chapter05
namespace CheckC05Apply

open Chapter02 (Expr)

example : four = .trans (.trans (.trans (.trans (.var "x")))) := rfl
example : mixed = .add (.trans (.var "x")) (.trans (.lit Chapter04.B)) := rfl

example : ex1aAnswer = Chapter05.opt four := by
  first
  | rfl
  | fail "ex1aAnswer: opt folds the children first; apply cancelPair once per layer, from the inside out."

example : Chapter05.opt four = ex1aAnswer := ex1a
example : Chapter04.Steps four (.var "x") := ex1b
example : Chapter05.NoPair mixed := ex1c
example : Chapter05.opt mixed = mixed := ex1d

end CheckC05Apply

#print axioms ex1aAnswer
#print axioms ex1a
#print axioms ex1b
#print axioms ex1c
#print axioms ex1d
