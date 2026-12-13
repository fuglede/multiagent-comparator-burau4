import Proofs.CompassHeightsMinimum

/-! A secondary measure for strips with a fixed roof. -/
namespace Burau4.Compass.Heights
open Polynomial Matrix
noncomputable section

open Pivot

def visits (n k : ℤ) : List Bool → ℕ
  | [] => 0
  | d::w => (if k = n then 1 else 0) + visits n (k + rise [d]) w

variable {n k : ℤ} {w v : List Bool}

theorem visits_append :
    visits n k (w++v) = visits n k w + visits n (k + rise w) v := by
  induction w generalizing k with
  | nil => simp [visits]
  | cons d w ih =>
    rw [List.cons_append,visits,visits,ih,← Nat.add_assoc,add_assoc k,← rise_append]
    rfl

theorem visits_rotate (h : rise (w++v) = 0) :
    visits n (k+rise w) (v++w) = visits n k (w++v) := by
  rw [rise_append] at h
  rw [visits_append,visits_append,add_assoc,h,add_zero,Nat.add_comm]

theorem visits_pos (h : k = n) (hw : w ≠ []) : 0 < visits n k w := by
  cases w with
  | nil => contradiction
  | cons d w => simp [visits,h]

theorem visits_zero (h : visits n k w = 0) (he : k + rise w ≠ n) (hb : Band n k w) :
    Band (n-1) k w := by
  intro l r e
  have hh := hb l r e
  suffices k+rise l ≠ n by omega
  intro ha
  subst w
  rw [visits_append] at h
  by_cases hr : r = []
  · rw [hr,List.append_nil] at he; contradiction
  · have := visits_pos ha hr
    omega

theorem move_levels (a : Bool) (c : Leg) (k : ℤ) :
    k - a.toNat + rise (Pivot.block (!a) (Pivot.other c)) =
      k + rise (Pivot.block a c) - (Pivot.advance a c).toNat := by
  cases a <;> cases c <;> simp [Pivot.block,Pivot.advance,Pivot.other] <;> omega

theorem next_level (a : Bool) (c : Leg) (hk : k % 3 = if a then 1 else 2) :
    (k + rise (Pivot.block a c)) % 3 = if Pivot.advance a c then 1 else 2 := by
  cases a <;> cases c <;> simp [Pivot.block,Pivot.advance] at hk ⊢ <;> omega

theorem stay (a : Bool) (l : List Leg) (hk : k % 3 = if a then 1 else 2)
    (hb : Band n k (read a l)) :
    Band n (k-a.toNat) (change a l) := by
  induction l generalizing a k with
  | nil =>
    have := hb.start
    change Band _ _ []
    rw [band_nil]
    cases a <;> simp at hk ⊢ <;> omega
  | cons c l ih =>
    rw [Pivot.read,band_append] at hb
    rw [Pivot.change_cons,band_append,move_levels]
    refine ⟨?_,ih _ (next_level _ _ hk) hb.2⟩
    cases a <;> cases c <;>
      simp [Pivot.block,Pivot.other,band_cons] at hk hb ⊢ <;> omega


theorem one_visit (a : Bool) (c : Leg) (hk : k % 3 = if a then 1 else 2)
    (hb : Band n k (Pivot.block a c)) (hn : n % 3 ≠ 2) :
    let b := visits n (k-a.toNat) (Pivot.block (!a) (Pivot.other c))
    let t := visits n k (Pivot.block a c)
    b ≤ t ∧ (b = t → t = 0 ∨ k + rise (Pivot.block a c) = n) := by
  cases a <;> cases c <;>
    simp [Pivot.block,Pivot.other,band_cons,visits] at hk hb ⊢ <;>
    (try split_ifs) <;> first | omega | simp

theorem fewer (a : Bool) (l : List Leg) (hk : k % 3 = if a then 1 else 2)
    (hb : Band n k (read a l)) (hn : n % 3 ≠ 2) (he : k + rise (read a l) < n) :
    let b := visits n (k-a.toNat) (change a l)
    let t := visits n k (read a l)
    b ≤ t ∧ (b = t → t = 0 ∧ k < n) := by
  induction l generalizing a k with
  | nil => simp [Pivot.read,change,visits] at he ⊢; exact he
  | cons c l ih =>
    rw [Pivot.read,band_append] at hb
    rw [Pivot.read,rise_append,← add_assoc] at he
    have hu := ih _ (next_level _ _ hk) hb.2 he
    have hp := one_visit _ _ hk hb.1 hn
    simp only [Pivot.change_cons,Pivot.read,visits_append,move_levels]
    have hv : k = n → 0 < visits n k (Pivot.block a c) :=
      fun h => visits_pos h (by cases c <;> simp [Pivot.block])
    have := hb.1.start
    dsimp only at hu hp
    omega
end
end Burau4.Compass.Heights
