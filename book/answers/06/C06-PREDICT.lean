import Chapter06.Core

open Chapter05 (Observation)

def saved : Observation := .ok [((1, 3), [[4, 2, 0]]), Chapter01.view Chapter01.sample]
def empty : Observation := .error (.stackUnderflow 2)
def wrongShape : Observation := .error (.eval (.shapeMismatch (2, 3) (3, 1)))
