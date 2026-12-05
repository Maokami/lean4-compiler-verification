namespace Chapter01

-- book:firstTerms
#eval (2 + 3 : Nat)
#check (2 + 3 : Nat)
#check ((2 + 3 : Nat) = 5)
-- book:end

theorem fiveProof : (2 + 3 : Nat) = 5 := rfl

-- book:inspectProof
#check fiveProof
-- book:end

end Chapter01
