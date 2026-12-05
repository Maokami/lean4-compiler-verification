namespace C04LiteralCheck

open Chapter01 (sample transpose view)
open Chapter02 (Expr Env eval observe inputs)
open Chapter04 (walk)

private def isLiteral : Expr → Bool
  | .lit _ => true
  | _ => false

private def isZ : Expr → Bool
  | .var "z" => true
  | _ => false

private def literalResult := walk foldLiteral (.trans (.lit sample))
private def literalValue := observe (inputs sample sample) literalResult
private def expectedValue := view (transpose sample)

example : isLiteral literalResult = true := by
  first
  | decide
  | fail "foldLiteral: the transpose of a literal should produce a literal node."

example : literalValue = .ok expectedValue := by
  first
  | decide
  | fail "foldLiteral: check the shape and entries of the new literal."

example : isZ (walk foldLiteral (.trans (.trans (.var "z")))) = true := by
  first
  | decide
  | fail "foldLiteral: check that the existing pair rule still applies."

example : ∀ (ρ : Env) (e : Expr), eval ρ (walk foldLiteral e) = eval ρ e :=
  foldLiteral_value

end C04LiteralCheck

#print axioms foldLiteral
#print axioms foldLiteral_value
