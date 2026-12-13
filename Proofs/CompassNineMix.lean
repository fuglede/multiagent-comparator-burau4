import Proofs.CompassNineCounts

/-! Pairing P's and Q's assigned to the same point. Either every
minority letter can be paired, or at least one ninth of all steps can. -/
namespace Burau4.Compass.Nine
noncomputable section

def pairs (w : List Bool) := ∑ i : I, min (tally i true w) (tally i false w)

def best (w : List Bool) : Color := fun i => decide (tally i true w ≤ tally i false w)

theorem best_eq (w : List Bool) : errors (best w) w = pairs w := by
  rw [error_eq,pairs]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [best,min_def]

theorem constant_or_cut (x : Color) :
    (∀ i, x i = false) ∨ (∀ i, x i = true) ∨ (0 < pop x ∧ pop x < 9) := by
  by_cases hn : ∀ i, x i = false
  · exact .inl hn
  by_cases hp : ∀ i, x i = true
  · exact .inr (.inl hp)
  push Not at hn hp
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj⟩ := hp
  have he (k : I) : 0 ≤ flag (x k) ∧ flag (x k) ≤ 1 := by unfold flag; split <;> omega
  have hn : flag (x i) ≤ pop x :=
    Finset.single_le_sum (f := fun k => flag (x k)) (fun k _ => (he k).1) (Finset.mem_univ i)
  have hp := Finset.single_le_sum (f := fun k => 1 - flag (x k))
    (fun k _ => sub_nonneg.mpr (he k).2) (Finset.mem_univ j)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at hp
  simp [flag,hi] at hn
  simp only [show flag (x j) = 0 by simp [flag,hj],nsmul_eq_mul,Nat.cast_ofNat,mul_one] at hp
  right; right
  unfold pop at *
  omega

variable {w : List Bool}

theorem pairs_bound (h : regular w) :
    min (9 * minority w) w.length ≤ 9 * pairs w := by
  have hb := best_eq w
  unfold minority
  rcases constant_or_cut (best w) with he|he|⟨hs,ht⟩
  · rw [error_eq] at hb
    simp [he,tally_sum] at hb
    omega
  · rw [error_eq] at hb
    simp [he,tally_sum] at hb
    omega
  · have := (cut_bounds h (best w)).1 hs ht
    omega


theorem single_increment (d : Bool) (n : ℕ) :
    increment (point d) (List.replicate n d) = 8*sign d*n := by
  induction n with
  | zero => cases d <;> rfl
  | succ n ih =>
    rw [List.replicate_succ']
    have hh : finish (point d) [d] = point d := by cases d <;> rfl
    unfold increment at *
    rw [weight_append,hh,List.count_append,List.count_append]
    have he : weight (point d) [d] = 3*sign d := by cases d <;> decide
    rw [he]
    cases d <;> simp [sign] at * <;> omega

theorem has_both (h : regular w) (hn : 0 < w.length) (d : Bool) : 0 < w.count d := by
  rw [List.count_pos_iff]
  by_contra he
  have hr : w = List.replicate w.length (!d) := by
    refine List.eq_replicate_length.mpr ?_
    intro e hh
    cases e <;> cases d <;> first | rfl | contradiction
  have hh := single_increment (!d) w.length
  rw [← hr,(h _).2] at hh
  have he : sign (!d) ≠ 0 := by cases d <;> decide
  exact (mul_ne_zero (mul_ne_zero (by decide : (8 : ℤ) ≠ 0) he) (by omega)) hh.symm

theorem common_point (h : regular w) (hn : 0 < w.length) :
    ∃ i, 0 < tally i true w ∧ 0 < tally i false w := by
  by_contra! hh
  have he : pairs w = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have := hh i
    omega
  have hu := pairs_bound h
  have := has_both h hn true
  have := has_both h hn false
  unfold minority at hu
  omega

end
end Burau4.Compass.Nine
