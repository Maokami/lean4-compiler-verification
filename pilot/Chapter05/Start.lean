import Chapter05.Core

namespace Chapter05

open Chapter01 (sample column transpose)
open Chapter02 (inputs)

def pairLoads : List Instr := [.load "x", .load "y"]

-- book:tryHeights
#eval observeStack (run (inputs sample sample) [.load "x", .add] [])
#eval observeStack (run (inputs sample column) (pairLoads ++ [.add]) [])
#eval observeStack (run (inputs sample sample) (pairLoads ++ [.add]) [])
-- book:end

def literalSum : List Instr := [.load "x", .push (transpose sample), .transpose, .add]

-- book:tryLiteral
#eval observeStack (run (inputs sample column) literalSum [column])
-- book:end

-- book:tryAppend
#eval observeStack (run (inputs sample sample) (pairLoads ++ [.add, .transpose]) [])
#eval observeStack (run (inputs sample column) ((pairLoads ++ [.add]) ++ [.add]) [])
-- book:end

end Chapter05
