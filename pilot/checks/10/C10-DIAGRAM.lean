import Chapter10

open Chapter02 (S dDB)
open Chapter04 (D ρA bigE)
open Chapter07 (compile)
open Chapter09 (MStar)
open Chapter10 (Matches)

example : diagramStateA = .run [.transpose] [S, D] := by
  cases diagramMatchA
  rfl

example : diagramStateD = .fail (.eval dDB) := by
  cases diagramMatchD
  rfl

example : Matches [.transpose] [D] (.ok S) diagramStateA := diagramMatchA

example : Matches [.transpose] [D] (.error dDB) diagramStateD := diagramMatchD

example : MStar ρA (.run (compile bigE ++ [.transpose]) [D]) diagramStateA :=
  diagramStepsA

#print axioms diagramMatchA
#print axioms diagramMatchD
#print axioms diagramStepsA
