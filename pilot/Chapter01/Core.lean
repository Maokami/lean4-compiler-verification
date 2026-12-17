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

def natSample : Matrix := ⟨2, 3, fun i j => Int.ofNat (3 * i.val + j.val - 2)⟩

#eval view natSample

def A : Matrix := sample
def D : Matrix := column

theorem transpose_entry (m : Matrix) (i : Fin m.cols) (j : Fin m.rows) :
    (transpose m).entry i j = m.entry j i := by
  rfl

theorem transpose_twice (m : Matrix) : transpose (transpose m) = m := by
  cases m with
  | mk r c f => rfl

inductive Expr where
  | lit (matrix : Matrix)
  | var (name : String)
  | trans (child : Expr)

abbrev Env := String → Matrix

def value (ρ : Env) : Expr → Matrix
  | .lit m => m
  | .var x => ρ x
  | .trans e => transpose (value ρ e)

theorem value_lit (ρ : Env) (m : Matrix) : value ρ (.lit m) = m := rfl

theorem value_var (ρ : Env) (x : String) : value ρ (.var x) = ρ x := rfl

theorem value_trans (ρ : Env) (e : Expr) :
    value ρ (.trans e) = transpose (value ρ e) := rfl

def inputs (x y : Matrix) : Env :=
  fun name => if name == "x" then x else y

def ρA : Env := inputs A D
def ρD : Env := inputs D D

def doubleT : Expr := .trans (.trans (.var "x"))

#eval view (value ρA doubleT)
#eval view (value ρD doubleT)

theorem value_trans_trans (ρ : Env) (e : Expr) :
    value ρ (.trans (.trans e)) = value ρ e := by
  rw [value_trans, value_trans, transpose_twice]

def P : Matrix := ⟨2, 2, fun i j => Int.ofNat (i.val + j.val)⟩
def Q : Matrix := ⟨2, 2, fun i j => Int.ofNat (2 * i.val + j.val)⟩

def twice (m : Matrix) : (Nat × Nat) × List (List Int) :=
  view (value (fun _ => m) doubleT)

def once (m : Matrix) : (Nat × Nat) × List (List Int) :=
  view (value (fun _ => m) (.trans (.var "x")))

#eval [twice P, once P]
#eval [twice A, once A]
#eval [twice Q, once Q]

#guard once P == twice P
#guard (once A).1 != (twice A).1
#guard (once Q).1 == (twice Q).1 && (once Q).2 != (twice Q).2

def Z03 : Matrix := ⟨0, 3, fun i _ => i.elim0⟩
def Z30 : Matrix := ⟨3, 0, fun _ j => j.elim0⟩
def Z00 : Matrix := ⟨0, 0, fun i _ => i.elim0⟩

#eval view Z03
#eval view Z30
#eval view Z00
#eval view (transpose Z03)

def scaleMatrix (a : Int) (m : Matrix) : Matrix :=
  ⟨m.rows, m.cols, fun i j => a * m.entry i j⟩

theorem transpose_scale (a : Int) (m : Matrix) :
    transpose (scaleMatrix a m) = scaleMatrix a (transpose m) := rfl

end Chapter01
