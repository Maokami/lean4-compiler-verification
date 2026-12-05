import Chapter03.Start

open Chapter01 (Matrix)
open Chapter02 (Observation)

def sameShapeY : Matrix := ⟨3, 2, fun _ _ => 0⟩
def badShapeY : Matrix := ⟨2, 2, fun _ _ => 0⟩

def sameShapePrediction : Observation × Observation :=
  (.ok ((3, 2), [[-2, 1], [-1, 2], [0, 3]]),
   .ok ((3, 2), [[-4, 2], [-2, 4], [0, 6]]))

def badShapePrediction : Observation × Observation :=
  (.error (.shapeMismatch (3, 2) (2, 2)),
   .ok ((3, 2), [[-4, 2], [-2, 4], [0, 6]]))
