import Chapter04.Complete

namespace Chapter04

open Chapter01 (Matrix sample column)
open Chapter02 (inputs observe)

-- book:trialMatrices
def symmetric : Matrix :=
  ⟨2, 2, fun i j => Int.ofNat (i.val + j.val)⟩

def asymmetric : Matrix :=
  ⟨2, 2, fun i j => Int.ofNat (2 * i.val + j.val)⟩
-- book:end

def trial (m : Matrix) :=
  let ρ := inputs m m
  (observe ρ probe, observe ρ (walk badDrop probe))

-- book:tryBad
#eval trial symmetric
#eval trial sample
#eval trial asymmetric
-- book:end

-- book:tryFold
#eval [observe (inputs sample sample) nested,
       observe (inputs sample sample) (walk cancelPair nested)]
#eval [observe (inputs sample column) nested,
       observe (inputs sample column) (walk cancelPair nested)]
-- book:end

end Chapter04
