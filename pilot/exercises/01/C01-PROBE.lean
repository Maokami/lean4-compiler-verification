import Chapter01.Start

open Chapter01

def rectangle : Matrix := ⟨0, 0, fun _ _ => 0⟩
def square : Matrix := ⟨0, 0, fun _ _ => 0⟩

def rectanglePrediction : (Nat × Nat) × List (List Int) := ((0, 0), [])
def squarePrediction : (Nat × Nat) × List (List Int) := ((0, 0), [])
