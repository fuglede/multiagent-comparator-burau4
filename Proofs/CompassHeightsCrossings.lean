import Proofs.CompassHeightsResidue

/-! Count traversals of the edges separating successive triples of levels. -/
namespace Burau4.Compass.Heights
open Polynomial Matrix
noncomputable section

open Pivot

def charge (k : ℤ) (d : Bool) : ℕ :=
  if (k + (if d then 1 else 0)) % 3 = 0 then 1 else 0

def crossings (k : ℤ) : List Bool → ℕ
  | [] => 0
  | d::w => charge k d + crossings (k + rise [d]) w

variable {n k : ℤ} {w v : List Bool}

theorem crossings_append :
    crossings k (w++v) = crossings k w + crossings (k + rise w) v := by
  induction w generalizing k with
  | nil => simp [crossings]
  | cons d w ih =>
    rw [List.cons_append,crossings,crossings,ih,← Nat.add_assoc,add_assoc k,← rise_append]
    rfl

theorem crossings_rotate (h : rise (w++v) = 0) :
    crossings (k+rise w) (v++w) = crossings k (w++v) := by
  rw [rise_append] at h
  rw [crossings_append,crossings_append,add_assoc,h,add_zero,Nat.add_comm]

theorem crossings_flip (hn : n % 3 = 2) :
    crossings (n-k) (flip w) = crossings k w := by
  induction w generalizing k with
  | nil => rfl
  | cons d w ih =>
    change crossings _ ((!d)::flip w) = _
    rw [crossings,crossings,show [!d] = flip [d] from rfl,rise_flip,
      show n-k + -rise [d] = n-(k+rise [d]) by omega,ih]
    congr 1
    cases d <;> simp [charge] <;> split_ifs <;> omega

/-- Count bounces from level 2 modulo 3 back to itself across an edge. -/
def bounces : Bool → List Leg → ℕ
  | _, [] => 0
  | a, c::l => (if a = false ∧ c = .back then 1 else 0) + bounces (Pivot.advance a c) l

theorem cost (a : Bool) (c : Leg) (hk : k % 3 = if a then 1 else 2) :
    crossings (k-a.toNat) (Pivot.block (!a) (Pivot.other c)) +
      2 * (if a = false ∧ c = .back then 1 else 0) = crossings k (Pivot.block a c) := by
  cases a <;> cases c <;>
    simp [Pivot.block,Pivot.other,crossings,charge] at hk ⊢ <;> (try split_ifs) <;> omega

theorem saved (a : Bool) (l : List Leg) (hk : k % 3 = if a then 1 else 2) :
    crossings (k-a.toNat) (change a l) + 2 * bounces a l = crossings k (read a l) := by
  induction l generalizing a k with
  | nil => rfl
  | cons c l ih =>
    rw [Pivot.read,Pivot.change_cons,crossings_append,crossings_append,move_levels,bounces]
    have := ih _ (next_level _ c hk)
    have := cost a c hk
    omega

end
end Burau4.Compass.Heights
