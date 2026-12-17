import Chapter06

open Chapter04 (ρA ρD)
open Chapter06

-- 정리 6.3 또는 그 따름을 쓴다 · Use Theorem 6.3 or its corollary.
theorem failure_on_A :
    run ρA (foldedCode ++ [.add]) [] = .error (.stackUnderflow 2) := by
  sorry

theorem failure_on_D :
    run ρD (foldedCode ++ [.add]) [] =
      .error (.eval (.shapeMismatch (3, 1) (2, 3))) := by
  sorry
