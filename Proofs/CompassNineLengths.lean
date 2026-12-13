import Proofs.CompassNinePrice

/-! The minimum length comes from the sum of absolute demands.
Any longer lift requires opposite signs in a common orbit. -/
namespace Burau4.Compass.Nine
noncomputable section

def mixed (l : Runs) := ∃ i, usable l i true ∧ usable l i false

open Classical in
def direction (l : Runs) (i : I) : ℤ :=
  if demand l i < 0 ∨ (demand l i = 0 ∧ usable l i true) then -1 else 1

variable {l m : Runs}

theorem direction_unit (l : Runs) (i : I) :
    direction l i = 1 ∨ direction l i = -1 := by unfold direction; split <;> simp

theorem direction_abs (l : Runs) (i : I) :
    direction l i * demand l i = |demand l i| := by
  unfold direction
  split
  · rw [abs_of_nonpos (by omega),neg_one_mul]
  · rw [abs_of_nonneg (by omega),one_mul]

theorem direction_partner (h : baseTest (residues l)) (i : I) :
    direction l (partner l i) = direction l i := by
  have he : usable l (partner l i) true ↔ usable l i true := by
    simp only [usable,involution h,or_comm]
  unfold direction
  split_ifs <;> first | rfl | simp_all only [same_demand h,not_true_eq_false]

theorem mixed_of_wrong (h : possible l) (hw : wrong (direction l) l) : mixed l := by
  obtain ⟨i,d,ha,hh⟩ := hw
  obtain ⟨_,hf,ht⟩ := h.2 i
  refine ⟨i,?_⟩
  cases d
  · have hu : usable l i false := .inl ha
    refine ⟨?_,hu⟩
    unfold direction sign at hh
    split at hh
    · rename_i hneg
      exact hneg.elim ht And.right
    · exact (hh rfl).elim
  · have hu : usable l i true := .inl ha
    refine ⟨hu,hf ?_⟩
    unfold direction sign at hh
    split at hh
    · exact (hh rfl).elim
    · rename_i hpos
      by_contra! hle
      exact hpos (or_iff_not_imp_left.mpr fun hn => ⟨by omega,hu⟩)

theorem bill_diff (h : Extends l m) (ht : linearTest m) :
    mass l = 36*(bill (direction l) m - bill (direction l) l) := by
  have hb := (necessary h ht).1
  let e : I ≃ I := Equiv.ofBijective _ (exit_bijective (residues l))
  let f (i : I) := direction l i * net i m - direction l i * net i l
  have hs : ∑ i : I, f (partner l i) = ∑ i : I, f i := e.sum_comp f
  have he (i : I) : |demand l i| = 18 * (f (partner l i) + f i) := by
    have hu : demand m i = 0 := sub_eq_zero.mpr (ht.2 i).symm
    rw [h.demand_eq,sub_eq_zero] at hu
    rw [← direction_abs,hu]
    simp only [f,direction_partner hb]
    ring
  unfold mass
  simp only [he,← Finset.mul_sum,Finset.sum_add_distrib,hs]
  unfold f bill
  rw [Finset.sum_sub_distrib]
  ring

theorem excess_length (h : Extends l m) (ht : linearTest m) :
    ∃ k : ℕ, 6*((writeRuns m).length : ℤ) = budget l + 72*k ∧ (0 < k → mixed l) := by
  obtain ⟨k,hk,hw⟩ := h.price _ (direction_unit l)
  exact ⟨k,by rw [budget,bill_diff h ht]; omega,
    fun hn => mixed_of_wrong (necessary h ht) (hw hn)⟩

end
end Burau4.Compass.Nine
