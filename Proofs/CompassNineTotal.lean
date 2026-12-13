import Proofs.CompassNineLinear

/-! The sum of the nine linear constraints already gives the
integer moment equation and the closure congruence. -/
namespace Burau4.Compass.Nine
noncomputable section

theorem sum_weight (w : List Bool) :
    ∑ i : I, weight i w = 3*((w.count false : ℤ)-w.count true) := by
  induction w with
  | nil => simp [weight,fees,hits]
  | cons d w ih =>
    have he (i : I) : weight i (d::w) = weight (finish i w) [d] + weight i w :=
      weight_append i [d] w
    let e : I ≃ I := Equiv.ofBijective _ (exit_bijective w)
    have ht : ∑ i : I, weight (finish i w) [d] = ∑ i : I, weight i [d] :=
      e.sum_comp (fun i => weight i [d])
    have hu : ∑ i : I, weight i [d] = if d then -3 else 3 := by
      cases d <;> decide
    simp only [he,Finset.sum_add_distrib,ht,hu,ih]
    cases d <;> simp <;> omega

variable {l : Runs}

theorem moment_of_allocation (ha : ∀ i, 18*paired i l = target i (residues l)) :
    Closed (writeRuns l) ∧ moment (writeRuns l) = (high (writeRuns l) : ℤ)+1 := by
  let w := writeRuns l
  have he (i : I) : weight i (w++w) = 1 - offset w := by
    have hu : offset w = offset (residues l) := offset_residues l []
    rw [hu,show w = writeRuns l from rfl,(doubled l i).2.2,ha,target]
    ring
  have hs := sum_weight (w++w)
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,List.count_append,
    offset,Nat.cast_add] at hs
  have := counts w
  change Closed w ∧ moment w = (high w : ℤ)+1
  unfold Closed high
  omega

theorem joint_iff (l : Runs) :
    linearTest l ↔
      let w := writeRuns l
      Closed w ∧ moment w = (high w : ℤ)+1 ∧ scalarJet (w++w) (high w*2) := by
  constructor
  · intro h
    obtain ⟨hc,hm⟩ := moment_of_allocation h.2
    exact ⟨hc,hm,(linear_iff hc hm).mp h⟩
  · rintro ⟨hc,hm,he⟩
    exact (linear_iff hc hm).mpr he

end
end Burau4.Compass.Nine
