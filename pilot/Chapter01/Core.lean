namespace Chapter01

structure Matrix where
  rows : Nat
  cols : Nat
  entry : Fin rows → Fin cols → Int

def transpose (m : Matrix) : Matrix :=
  ⟨m.cols, m.rows, fun i j => m.entry j i⟩

def shape (m : Matrix) : Nat × Nat := (m.rows, m.cols)

def toRows (m : Matrix) : List (List Int) :=
  (List.finRange m.rows).map fun i => (List.finRange m.cols).map (m.entry i)

def view (m : Matrix) : (Nat × Nat) × List (List Int) := (shape m, toRows m)

def sample : Matrix :=
  ⟨2, 3, fun i j => Int.ofNat (3 * i.val + j.val) - 2⟩

def column : Matrix :=
  ⟨3, 1, fun i _ => 2 - Int.ofNat i.val⟩

end Chapter01
