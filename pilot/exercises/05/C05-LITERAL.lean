import Chapter05

open Chapter01 (Matrix transpose)
open Chapter02 (Expr)
open Chapter04
open Chapter05

inductive Rewrites₂ : Expr → Expr → Prop where
  | pair (d : Expr) : Rewrites₂ (.trans (.trans d)) d
  | lit (m : Matrix) : Rewrites₂ (.trans (.lit m)) (.lit (transpose m))
  | inT {u v : Expr} : Rewrites₂ u v → Rewrites₂ (.trans u) (.trans v)
  | inL {u v : Expr} (r : Expr) : Rewrites₂ u v → Rewrites₂ (.add u r) (.add v r)
  | inR (l : Expr) {u v : Expr} : Rewrites₂ u v → Rewrites₂ (.add l u) (.add l v)

-- (1a) 새 가지 · The new case
theorem Rewrites₂.sound {u v : Expr} (h : Rewrites₂ u v) : u ≈ v := by
  induction h with
  | pair d => exact trans_trans d
  | lit m => sorry
  | inT _ ih => exact congr_trans ih
  | inL r _ ih => exact congr_addL r ih
  | inR l _ ih => exact congr_addR l ih

def foldLiteral : Expr → Expr
  | .lit m => .lit (transpose m)
  | .trans d => d
  | c => .trans c

-- (1b)
theorem foldLiteral_equiv (c : Expr) : foldLiteral c ≈ .trans c := by
  cases c with
  | lit m => sorry
  | trans d => exact equiv_symm (trans_trans d)
  | var x => exact equiv_refl _
  | add l r => exact equiv_refl _

theorem foldLiteral_walk (e : Expr) : walk foldLiteral e ≈ e :=
  walk_equiv foldLiteral foldLiteral_equiv e

-- 결과를 적는다 · Write down the result
def foldedB : Expr := sorry

theorem foldedB_spec : walk foldLiteral (.trans (.lit B)) = foldedB := sorry
