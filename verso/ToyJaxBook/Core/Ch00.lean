namespace Chapter00

#eval 2 * 3 + 1

#check (2, 3)

abbrev Shape := Nat × Nat

def swapShape (s : Shape) : Shape := (s.2, s.1)

def entries (s : Shape) : Nat := s.1 * s.2

#eval swapShape (2, 3)
#eval entries (2, 3)
#check swapShape

structure Input where
  name : String
  shape : Shape
deriving Repr

def inputX : Input := ⟨"x", (2, 3)⟩

#eval inputX
#eval inputX.shape

inductive Orientation where
  | wide
  | tall
  | square
deriving Repr

def orientation (s : Shape) : Orientation :=
  if s.1 < s.2 then .wide
  else if s.2 < s.1 then .tall
  else .square

#eval orientation (2, 3)
#eval orientation (swapShape (2, 3))

def entryCounts : List Shape → List Nat
  | [] => []
  | s :: rest => entries s :: entryCounts rest

#eval entryCounts [(2, 3), (3, 1)]

def totalEntries (l : List Shape) : Nat := (l.map entries).sum

#eval totalEntries [(2, 3), (3, 1)]

theorem swap_23 : swapShape (2, 3) = (3, 2) := by
  rfl

theorem swapShape_swapShape (s : Shape) : swapShape (swapShape s) = s := by
  cases s
  rfl

theorem entries_swap_twice (s : Shape) :
    entries (swapShape (swapShape s)) = entries s := by
  rw [swapShape_swapShape]

theorem entries_swap (s : Shape) : entries (swapShape s) = entries s := by
  rw [entries, entries, Nat.mul_comm]
  rfl

theorem entries_pos {s : Shape} : 0 < s.1 → 0 < s.2 → 0 < entries s := by
  intro h₁ h₂
  apply Nat.mul_pos
  exact h₁
  exact h₂

theorem entries_swap_pos {s : Shape} (h₁ : 0 < s.1) (h₂ : 0 < s.2) :
    0 < entries (swapShape s) := by
  have h : 0 < entries s := entries_pos h₁ h₂
  rw [entries_swap]
  exact h

def IsSquare (s : Shape) : Prop := s.1 = s.2

theorem facts_23 : swapShape (2, 3) = (3, 2) ∧ entries (2, 3) = 6 := by
  constructor
  · rfl
  · rfl

theorem six_entries : ∃ s : Shape, entries s = 6 ∧ s.1 < s.2 := by
  exact ⟨(2, 3), rfl, by decide⟩

theorem swapped_entries {n : Nat} (h : ∃ s : Shape, entries s = n) :
    ∃ t : Shape, entries t = n := by
  obtain ⟨s, hs⟩ := h
  exact ⟨swapShape s, by rw [entries_swap]; exact hs⟩

theorem entries_zero {s : Shape} (h : s.1 = 0 ∨ s.2 = 0) : entries s = 0 := by
  cases h with
  | inl h₁ => rw [entries, h₁, Nat.zero_mul]
  | inr h₂ => rw [entries, h₂, Nat.mul_zero]

theorem not_square_23 : ¬ IsSquare (2, 3) := by
  intro h
  cases h

theorem isSquare_swap (s : Shape) : IsSquare (swapShape s) ↔ IsSquare s := by
  constructor
  · intro h
    exact h.symm
  · intro h
    exact h.symm

theorem totalEntries_append (l₁ l₂ : List Shape) :
    totalEntries (l₁ ++ l₂) = totalEntries l₁ + totalEntries l₂ := by
  simp [totalEntries]

example (l₁ l₂ : List Shape) :
    totalEntries (l₁ ++ l₂) = totalEntries l₁ + totalEntries l₂ := by
  simp only [totalEntries, List.map_append, List.sum_append]

example (n : Nat) : entries (2, n) = n + n := by
  simp only [entries]
  omega

example (s : Shape) (h₁ : s.1 ≤ 2) (h₂ : s.2 ≤ 3) : s.1 + s.2 ≤ 5 := by
  omega

example : totalEntries [(2, 3), (3, 1)] = 9 := by
  decide

end Chapter00
