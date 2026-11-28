import Proofs.Nielsen
import Proofs.LongSyllables

namespace Burau4.Nielsen

local notation "a" => FreeGroup.of false
local notation "b" => FreeGroup.of true

private def base : FreeGroup Bool := a * b * a⁻¹ * b⁻¹

private theorem base_ne_one : base ≠ 1 := by
  decide

/-- A shear of the cube commutator gives a detected word with short syllables. -/
theorem detects_sheared_cube_commutator :
    rho (foldFree (a ^ 3 * (a * b) ^ 3 * (a ^ 3)⁻¹ * ((a * b) ^ 3)⁻¹)) ≠ 1 := by
  let cube := LongSyllables.powers (fun _ => 0)
  have hcube : rho (foldFree (cube base)) ≠ 1 := by
    intro h
    apply base_ne_one
    apply LongSyllables.powers_injective (fun _ => 0)
    change rho (foldFree (cube base)) = ((rho.comp foldFree).comp cube) 1
    simpa only [map_one] using h
  have hr := (reword_ker [.leftMultiplySecond] (cube base)).not.mpr hcube
  simpa [reword, cube, LongSyllables.powers, base, Move.image] using hr

end Burau4.Nielsen
