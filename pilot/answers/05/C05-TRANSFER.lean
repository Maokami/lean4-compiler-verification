import Chapter05.Core

open Chapter01 (column)
open Chapter05 (Instr)

def prepare : List Instr := [.load "x", .transpose, .push column]
def combine : List Instr := [.add]
