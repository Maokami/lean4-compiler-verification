import Chapter03
namespace CheckC03Literal

open Chapter01 (Matrix transpose)
open Chapter02 (Expr)

example (d : Expr) : Rewrites₂ (.trans (.trans d)) d := .pair d
example (m : Matrix) : Rewrites₂ (.trans (.lit m)) (.lit (transpose m)) := .lit m
example {u v : Expr} (h : Rewrites₂ u v) : Rewrites₂ (.trans u) (.trans v) := .inT h
example {u v : Expr} (r : Expr) (h : Rewrites₂ u v) :
    Rewrites₂ (.add u r) (.add v r) := .inL r h
example (l : Expr) {u v : Expr} (h : Rewrites₂ u v) :
    Rewrites₂ (.add l u) (.add l v) := .inR l h

example (m : Matrix) : foldLiteral (.lit m) = .lit (transpose m) := rfl
example (d : Expr) : foldLiteral (.trans d) = d := rfl
example (x : String) : foldLiteral (.var x) = .trans (.var x) := rfl
example (l r : Expr) : foldLiteral (.add l r) = .trans (.add l r) := rfl

example : foldedB = Chapter03.walk foldLiteral (.trans (.lit Chapter03.B)) := by
  first
  | rfl
  | fail "foldedB: walk first folds the child ⟨B⟩, then applies foldLiteral at the root."

example (c : Expr) : foldLiteral c ≈ .trans c := foldLiteral_equiv c
example (e : Expr) : Chapter03.walk foldLiteral e ≈ e := foldLiteral_walk e
example : Chapter03.walk foldLiteral (.trans (.lit Chapter03.B)) = foldedB := foldedB_spec

end CheckC03Literal

theorem checkC03LiteralSound {u v : Chapter02.Expr} (h : Rewrites₂ u v) : u ≈ v :=
  h.sound

#print axioms checkC03LiteralSound
#print axioms foldLiteral_equiv
#print axioms foldLiteral_walk
#print axioms foldedB
#print axioms foldedB_spec
