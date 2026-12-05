import Chapter05.Core

open Chapter05 (Observation)

def shortPrediction : Observation := .error (.stackUnderflow 2)
def mismatchPrediction : Observation := .error (.eval (.shapeMismatch (3, 1) (3, 2)))
def repairedPrediction : Observation := .ok [((3, 1), [[4], [2], [0]])]
