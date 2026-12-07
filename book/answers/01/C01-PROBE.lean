import Chapter01.Start

open Chapter01

def rectangle : Matrix := ⟨1, 2, fun _ j => Int.ofNat j.val - 1⟩
def square : Matrix := ⟨2, 2, fun i j => Int.ofNat (2 * i.val + j.val)⟩

def rectanglePrediction : (Nat × Nat) × List (List Int) := ((2, 1), [[-1], [0]])
def squarePrediction : (Nat × Nat) × List (List Int) := ((2, 2), [[0, 2], [1, 3]])
