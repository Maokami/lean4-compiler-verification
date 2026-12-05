import Chapter02.Core

open Chapter01 (Matrix sample)
open Chapter02 (Observation)

def rowMismatch : Matrix := sample
def colMismatch : Matrix := sample

def rowPrediction : Observation := .ok ((0, 0), [])
def colPrediction : Observation := .ok ((0, 0), [])
