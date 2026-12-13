import Proofs.CompassPoleHead

/-! The bound of eight depends only on the suffix. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


theorem leading_odd {i k e M b p : ℤ} {t : Data}
    (ht : t.e=1 ∨ t.e= -1) (he : e=1 ∨ e= -1)
    (hi : i ≠ 0) (ho : i ≠ 1) (hk : parity k= -1)
    (h : viable (join (join (datum i k) (insideData e M b)) t)) : i ∈ headLevels p t := by
  have u := h.1
  simp only [join,datum,block,insideData,hk] at u
  have ha : 2*(i/2) = t.c ∨ 2*(i/2) = -t.c := by
    rcases ht with f|f <;> rcases he with g|g <;> rw [f,g] at u <;> omega
  rw [headLevels,ite_eq_right (by omega)]
  simp; omega

theorem head_mem {i k : ℤ} {u : F2} {w : Walk} (hi : i ≠ 0) (ho : i ≠ 1) (hk : k ≠ 0)
    (hu : u ∈ H) (h : accepts (vec (generator i k*u*Y w))) : (i,k) ∈ heads w := by
  have hp : k*penalty i = -(accumulate w).p := by
    obtain ⟨_,_,a⟩ := inner_correct hu
    have e := ((((correct_gen i k).mul a).mul (correct_word w)).test h).1
    simp only [combine,entry,innerStats] at e
    omega
  obtain ⟨M,_,_,v⟩ := vertex_data hu
  have a := (((reads_gen i k).mul v).mul (reads_word w)).check h
  apply lift_mem hi ho hp
  rcases signs k with e|e
  · have hn : -(accumulate w).p ≠ 0 := by
      rw [← hp]; exact mul_ne_zero hk (mul_ne_zero hi (sub_ne_zero.mpr ho))
    exact leading_even (data_sign w) (signs M) e hp hn a
  · exact leading_odd (data_sign w) (signs M) hi ho e a

theorem head_no {i k : ℤ} {u v t : F2} {w : Walk}
    (hi : i ≠ 0) (ho : i ≠ 1) (hk : k ≠ 0)
    (hu : u ∈ H) (hv : v ∈ H) (ht : t ∈ H) (hne : (i,k) ∉ heads w) :
    ¬ hit (v*(generator i k*u*Y w)*t) := by
  intro h
  exact hne (head_mem hi ho hk hu ((accepts_both hv ht _).mp ((accepts_iff _).mpr (.start h))))

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
