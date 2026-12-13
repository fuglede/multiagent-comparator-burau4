import Proofs.CompassIncidenceSeparated

/-! An exact remaining problem and its explicit witness for the two challenge statements. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


structure Remaining (w : Walk) : Prop extends Outer w where
  arithmetic : passes (accumulate w)
  close : ∀ i : ℤ, i ≠ 0 → i ≠ 1 → ¬ Separated i (Y w)
  unpaired : ∀ i j k : ℤ, i ≠ 0 → i ≠ 1 → k ≠ 0 → Y w ≠ generator i k*generator j (-k)

def scan (w : Walk) : Prop :=
  let p := vec (Y w)
  check ((excessWidth p).toNat / 3) p

theorem scan_iff (w : Walk) : scan w ↔ accepts (vec (Y w)) := (bounded_scan _).symm

theorem remaining {w : Walk} (h : Outer w) (a : accepts (vec (Y w))) : Remaining w := by
  refine ⟨h,arithmetic_test a,fun _ hi ho e => e.reject hi ho a,?_⟩
  intro i j k hi ho hk e
  rw [e] at a
  have heq := (opposite hi ho hk).mp a
  subst j
  apply h.off
  apply (mem_iff h.reduced).mp
  have he : generator i k*generator i (-k) = 1 := by
    simp only [generator,zpow_neg]
    group
  rw [e,he]
  exact H.one_mem

theorem counterexample {w : Walk} (h : Remaining w) (a : scan w) :
    testBraid (Y w) ≠ 1 ∧ rho (testBraid (Y w)) = 1 :=
  bad_certificate ⟨h.reduced,h.off,(scan_iff _).mp a⟩

theorem faithful_iff_remaining :
    Function.Injective rho ↔ ∀ w : Walk, Remaining w → ¬ scan w := by
  rw [faithful_iff_outer]
  exact ⟨fun h w e a => h w e.toOuter ((scan_iff _).mp a),
    fun h w e a => h w (remaining e a) ((scan_iff _).mpr a)⟩

theorem unfaithful_iff_remaining :
    (∃ b : Braid, b ≠ 1 ∧ rho b = 1) ↔ ∃ w : Walk, Remaining w ∧ scan w := by
  constructor
  · intro h
    obtain ⟨w,e,a⟩ := unfaithful_iff_outer.mp h
    exact ⟨w,remaining e a,(scan_iff _).mpr a⟩
  · rintro ⟨w,h,a⟩
    exact ⟨_,counterexample h a⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
