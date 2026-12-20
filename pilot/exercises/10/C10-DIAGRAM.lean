import Chapter10

open Chapter02 (S dDB)
open Chapter04 (D ρA bigE)
open Chapter07 (compile)
open Chapter09 (State MStar)
open Chapter10 (Matches)

def diagramStateA : State := sorry

def diagramStateD : State := sorry

theorem diagramMatchA : Matches [.transpose] [D] (.ok S) diagramStateA := by
  sorry

theorem diagramMatchD : Matches [.transpose] [D] (.error dDB) diagramStateD := by
  sorry

theorem diagramStepsA :
    MStar ρA (.run (compile bigE ++ [.transpose]) [D]) diagramStateA := by
  sorry
