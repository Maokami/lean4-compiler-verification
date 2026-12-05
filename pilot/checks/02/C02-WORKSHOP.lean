example : (∀ n, route (.ok n) = .ok (n + 1)) ∧
    (∀ msg, route (.error msg) = .error msg) := parcelRoute
#print axioms parcelRoute
