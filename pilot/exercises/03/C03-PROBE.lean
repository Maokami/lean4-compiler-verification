import Chapter03.Start

open Chapter01 (Matrix sample transpose)
open Chapter02 (Observation)

def sameShapeY : Matrix := transpose sample
def badShapeY : Matrix := transpose sample

def sameShapePrediction : Observation × Observation :=
  (.ok ((0, 0), []), .ok ((0, 0), []))

def badShapePrediction : Observation × Observation :=
  (.ok ((0, 0), []), .ok ((0, 0), []))
