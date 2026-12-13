import Proofs.CompassPoleProfile

/-! Explicit residue hypotheses that force the whole intervening matrix to specialize to a scalar. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


theorem four_norms {k : ℤ} (h : k%6 ≠ 0) :
    normE (radii (k%6) 4 0 3) ≠ 1 ∧ normE (radii (k%6) 9 4 12) ≠ 1 ∧
    normE (radii (k%6) 4 9 12) ≠ 1 ∧ normE (radii (k%6) 0 4 3) ≠ 1 := by
  rcases (by omega : k%6=1 ∨ k%6=2 ∨ k%6=3 ∨ k%6=4 ∨ k%6=5) with h|h|h|h|h <;>
    rw [h] <;> decide +kernel

theorem external_gen {i k : ℤ} (hi : 2 ≤ i%6) (hk : k%6 ≠ 0) (n : ℤ) :
    external (generator i k) n := by
  change normE _ ≠ 1
  rw [normZ]
  obtain ⟨a,b,c,d⟩ := table
  obtain ⟨e,f,g,h⟩ := four_norms hk
  rcases (by omega : i%6=2 ∨ i%6=3 ∨ i%6=4 ∨ i%6=5) with t|t|t|t
  · rw [profile (by omega) a]; exact e
  · rw [profile (by omega) b]; exact f
  · rw [profile (by omega) c]; exact g
  · rw [profile (by omega) d]; exact h

theorem matched_matrix {i k : ℤ} {u : F2} (hi : 2 ≤ i%6) (hk : k%6 ≠ 0)
    (hu : u ∈ H) (ha : accepts (vec (generator i k*u*generator i (-k)))) :
    ∃ m : ℤ, X u 0 0 = T (-m) ∧ m%2=0 ∧ Z u m = 1 :=
  matched_zero (by omega) (by omega) (by omega) hu (external_gen hi (by omega) _) ha

theorem matched_reject {i k : ℤ} {u : F2} {m : ℤ}
    (hi : 2 ≤ i%6) (hk : k%6 ≠ 0) (hu : u ∈ H)
    (he : X u 0 0 = T (-m)) (hz : Z u m ≠ 1) :
    ¬ accepts (vec (generator i k*u*generator i (-k))) := by
  intro ha
  obtain ⟨n,e,_,h⟩ := matched_matrix hi hk hu ha
  have := T_inj (he.symm.trans e)
  exact hz ((show n=m by omega) ▸ h)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
