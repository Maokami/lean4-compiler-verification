import Chapter02.Core

namespace Chapter02

open Chapter01 (sample column)

-- book:workedTrees
def workedTree : Expr := .add (.trans (.var "x")) (.lit ⟨3, 2, fun _ _ => 1⟩)
-- book:end

-- book:workedEnvs
def firstEnv := inputs sample sample
def changedX := inputs column sample
-- book:end

-- book:runWorked
#eval results firstEnv workedTree
#eval results changedX workedTree
-- book:end

end Chapter02
