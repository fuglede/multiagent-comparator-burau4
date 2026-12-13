import Proofs.CompassPoleEight

/-! All products of two arbitrary powers, even when their magnitudes differ. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


theorem pair_only {i j k l : ℤ} (hi : i ≠ 0) (ho : i ≠ 1) (hk : k ≠ 0)
    (h : accepts (vec (generator i k*generator j l))) :
    j = i ∧ l = -k := by
  have p := (((correct_gen i k).mul (correct_gen j l)).test h).1
  change k*penalty i + l*penalty j = 0 at p
  have hn : k*penalty i ≠ 0 := mul_ne_zero hk (mul_ne_zero hi (sub_ne_zero.mpr ho))
  have hm : j/2 ≠ 0 := by
    intro he
    rcases (by omega : j=0 ∨ j=1) with rfl|rfl <;> simp [penalty] at p <;> omega
  have hw : Together (i/2) (i%2) (j/2) (j%2) k l (rate i k) (rate j l) 1 0 0 := by
    apply options (by omega) hm (.inl rfl)
    have t : Reads 1 (insideData 1 0 0) := reads_one
    apply (((reads_gen i k).mul t).mul (reads_gen j l)).check
    rwa [mul_one]
  have e : j = i ∨ j = 1-i := by
    by_cases hj : j = i
    · exact .inl hj
    rcases hw with ⟨_,_,a⟩|⟨_,_,a,b⟩
    · have he := even_key hi ho hk p a
      rw [key_eq,key_eq] at he
      split_ifs at he <;> omega
    · rw [one_mul] at a
      exact False.elim (short_no hi ho p (short_of_odd hi ho hj p a b) h)
  have he : penalty j = penalty i := by
    rcases e with e|e <;> rw [e]; unfold penalty; ring
  have hl : l = -k := by
    rw [he] at p
    apply mul_right_cancel₀ (right_ne_zero_of_mul hn)
    linear_combination p
  rw [hl] at h
  exact ⟨(opposite hi ho hk).mp h,hl⟩

theorem pair_iff {i j k l : ℤ} {u v : F2} (hi : i ≠ 0) (ho : i ≠ 1) (hk : k ≠ 0)
    (hu : u ∈ H) (hv : v ∈ H) :
    accepts (vec (u*(generator i k*generator j l)*v)) ↔ j=i ∧ l= -k := by
  rw [accepts_both hu hv]
  refine ⟨pair_only hi ho hk,?_⟩
  rintro ⟨e,rfl⟩
  exact (opposite hi ho hk).mpr e

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
