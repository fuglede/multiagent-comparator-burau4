import Proofs.CompassPoleResidue

/-! The norm is never one in the six possible orders. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


theorem front_far {k : ℤ} (e : parity k= -1) :
    tripleNorm 4 (-k) 3 k (-2) k ≠ 1 ∧ tripleNorm (-3) (-k) (-2) k 3 k ≠ 1 := by
  rw [(norm_residue 4 3 (-2) k).2.2,(norm_residue (-3) (-2) 3 k).2.2]
  rcases odd_residue e with h|h|h <;> rw [h] <;> decide

theorem middle_far {k : ℤ} (e : parity k= -1) :
    tripleNorm 3 k 4 (-k) 3 k ≠ 1 ∧ tripleNorm (-2) k (-3) (-k) (-2) k ≠ 1 := by
  rw [(norm_residue 3 4 3 k).2.1,(norm_residue (-2) (-3) (-2) k).2.1]
  rcases odd_residue e with h|h|h <;> rw [h] <;> decide

theorem back_far {k : ℤ} (e : parity k= -1) :
    tripleNorm 3 k (-2) k (-3) (-k) ≠ 1 ∧ tripleNorm (-2) k 3 k 4 (-k) ≠ 1 := by
  rw [(norm_residue 3 (-2) (-3) k).1,(norm_residue (-2) 3 4 k).1]
  rcases odd_residue e with h|h|h <;> rw [h] <;> decide

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
