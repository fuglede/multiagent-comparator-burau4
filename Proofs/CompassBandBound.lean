import Proofs.CompassBandPenalty

/-! The cubic term excludes a single distance-two defect against three distance-one defects. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

def Shape (g p b : ℤ) : Prop :=
  0 ≤ g ∧ 2*g ≤ p ∧ (g ≤ 2 ∨ p ≤ 6 →
    (p = 2*g ∧ -6*g ≤ b ∧ b ≤ 6*g) ∨ (g = 2 ∧ p = 6 ∧ (b = -30 ∨ b = 30)))

theorem one_shape (j : ℤ) : Shape (gap j) (penalty j) (bias j) := by
  by_cases h : -2 ≤ j ∧ j ≤ 3
  · obtain ⟨hl,hu⟩ := h
    interval_cases j <;> unfold Shape <;> decide
  · have hh : 3 ≤ gap j := by unfold gap distance; split <;> omega
    have hp : penalty j = gap j * (gap j + 1) := by
      unfold penalty
      by_cases hj : j ≤ 0
      · rw [show gap j = -j by simp [gap,distance,hj]]; ring
      · rw [show gap j = j-1 by simp [gap,distance,hj]; omega]; ring
    have ht : 4*gap j ≤ penalty j := by rw [hp]; nlinarith
    unfold Shape
    omega

theorem zero_shape : Shape 0 0 0 := by unfold Shape; omega

theorem Shape.add {g p b k q c : ℤ} (h : Shape g p b) (e : Shape k q c) :
    Shape (g+k) (p+q) (b+c) := by
  unfold Shape at *
  omega

theorem part_shape (v : Walk) (d : Bool) :
    Shape (part d gap v) (part d penalty v) (part d bias v) := by
  induction v with
  | nil => exact zero_shape
  | cons p v ih =>
    obtain ⟨i,b⟩ := p
    simp only [part]
    split
    · exact (one_shape i).add ih
    · simpa only [zero_add] using ih

theorem sum_gap (v : Walk) : part true gap v + part false gap v = radius v := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    obtain ⟨i,_|_⟩ := p <;> simp [part,gap,radius] at ih ⊢ <;> omega

theorem Matched.both {v : Walk} (h : Matched v) (hr : 5 ≤ radius v) (d : Bool) :
    3 ≤ part d gap v := by
  have a := part_shape v true
  have b := part_shape v false
  have e := sum_gap v
  unfold Shape at a b
  unfold Matched at h
  cases d <;> omega

theorem three {w : Walk} (hn : w ≠ []) (hr : FreeGroup.IsReduced w)
    (h : run w = 1) (m r : ℤ) (d : Bool) :
    3 ≤ part d gap (slide m r (label w)) :=
  (matched_slide hn hr h m r).both (radius_bound hn hr h m r) d

end
end Burau4.Compass.Signal.Band
