import Proofs.CompassGateMoment

/-! Two integer tests for the entry in the adjacency criterion. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

structure Obstruction (w : Walk) : Prop where
  core : Trimmed w
  cubicZero : signed cubic w=0
  central : Three w → Pattern w ∧ pairs w=0

theorem obstruction {w : Walk} (t : Trimmed w) (e : zero (Y w)) :
    Obstruction w := by
  refine ⟨t,?_,fun h => ⟨pattern_of_trimmed t h e,?_⟩⟩
  · have a : D (Y w) 1 0=0 := (congrArg (mom 1) e).trans (map_zero _)
    rw [slope10] at a
    omega
  · have a : Q (Y w) 1 0=0 := (congrArg (mom 2) e).trans (map_zero _)
    rw [(central_moments h).2.2] at a
    omega

theorem faithful_iff_obstruction :
    Function.Injective rho ↔ ∀ w, Obstruction w → ¬zero (Y w) := by
  rw [faithful_iff_trimmed]
  exact ⟨fun f w h => f w h.core,fun f w t e => f w (obstruction t e) e⟩

theorem unfaithful_iff_obstruction :
    (∃ b : Braid, b≠1 ∧ rho b=1) ↔ ∃ w, Obstruction w ∧ zero (Y w) := by
  constructor
  · rintro ⟨b,n,e⟩
    by_contra! h
    exact n (faithful_iff_obstruction.mpr h (e.trans (map_one rho).symm))
  rintro ⟨w,h,e⟩
  exact ⟨_,bad_order h.core.reduced h.core.reject e⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
