import Chapter02.Core

open Chapter01 (Matrix)
open Chapter02 (Observation)

def rowMismatch : Matrix := ⟨4, 3, fun _ _ => 1⟩
def colMismatch : Matrix := ⟨2, 1, fun _ _ => 1⟩

def rowPrediction : Observation := .error (.shapeMismatch (4, 3) (2, 3))
def colPrediction : Observation := .error (.shapeMismatch (2, 1) (2, 3))
