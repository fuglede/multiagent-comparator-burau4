import Proofs.CompassPoleUnit

/-! No three powers of equal nonzero magnitude with both ends outside. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

theorem single_small {i d k l : ℤ} (hi : i= -4 ∨ i= -1 ∨ i=2 ∨ i=5)
    (hd : d=0 ∨ d=1) (hk : k=1 ∨ k= -1) (hl : Signed k l) :
    tripleNorm i k d l (1-i) (-k) ≠ 1 := by
  rcases hl with rfl|rfl <;> rcases hk with rfl|rfl <;> rcases hd with rfl|rfl <;>
    rcases hi with rfl|rfl|rfl|rfl <;> decide

theorem single_exclude {i d j k l m : ℤ} (hi : i ≠ 0) (ho : i ≠ 1) (hj : j ≠ 0)
    (hp : j ≠ 1) (hd : d=0 ∨ d=1) (hk : k ≠ 0) (hl : Signed k l) (hm : Signed k m) :
    ¬ accepts (vec (triple i k d l j m)) := by
  intro a
  have t := triple_test a
  rw [triple,← mul_assoc] at a
  have h : m= -k := by
    rcases hm with rfl|h
    · obtain ⟨_,_,e,_⟩ := single_stats hd l
      have g := (bridge_test e a).1
      simp only [bridge,combine,entry,innerStats,add_zero,← mul_add] at g
      have := (mul_eq_zero.mp g).resolve_left hk
      have := (costs hi ho).pos; have := (costs hj hp).pos
      omega
    · exact h
  subst m
  have hn : l ≠ 0 := by unfold Signed at hl; omega
  obtain ⟨rfl,h,M,v,s⟩ := single_reflect hi ho hd hk hn a
  have he := single_unit hi ho hd hl (odd_reflect hl v s) a
  exact single_small (single_bound hi ho hl he h) hd he hl t

theorem all_three {i d j k l m : ℤ} (hi : i ≠ 0) (ho : i ≠ 1) (hj : j ≠ 0)
    (hp : j ≠ 1) (hk : k ≠ 0) (hl : Signed k l) (hm : Signed k m) :
    ¬ accepts (vec (triple i k d l j m)) := by
  by_cases hd : d=0 ∨ d=1
  · exact single_exclude hi ho hj hp hd hk hl hm
  · exact triple_exclude (costs hi ho) (costs (by omega) (by omega)) (costs hj hp) hk hl hm

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
