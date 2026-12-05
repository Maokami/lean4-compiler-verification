namespace CheckTrace

open Chapter01 (sample column)
open Chapter02

private def expectedTree : Expr := .trans (.add (.var "x") (.var "y"))
private def expectedA := results (inputs sample sample) expectedTree
private def expectedB := results (inputs column sample) expectedTree

private def hasExpectedTree : Expr → Bool
  | .trans (.add (.var "x") (.var "y")) => true
  | _ => false

example : hasExpectedTree practiceTree = true := by
  first
  | decide
  | fail "practiceTree: check the constructors and child order."

example : traceA = expectedA := by
  first
  | decide
  | fail "traceA: check the observations in environment A."

example : traceB = expectedB := by
  first
  | decide
  | fail "traceB: check the observations in environment B."

end CheckTrace

#print axioms practiceTree
#print axioms traceA
#print axioms traceB
