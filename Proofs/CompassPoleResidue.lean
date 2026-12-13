import Proofs.CompassPoleNorm

/-! Reduce all odd magnitudes to three choices in the norm test. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


theorem power_residue (u : K7ˣ) (hu : u^(6:ℤ)=1) (k : ℤ) : u^k = u^(k%6) := by
  calc
    _ = u^(k%6+6*(k/6)) := by rw [Int.emod_add_mul_ediv]
    _ = _ := by rw [zpow_add,zpow_mul,hu,one_zpow,mul_one]

theorem diag_residue (u : K7ˣ) (hu : u^(6:ℤ)=1) (k : ℤ) :
    diag7 u k = diag7 u (k%6) ∧ diag7 u (-k) = diag7 u (-(k%6)) := by
  constructor <;> funext v <;> simp only [diag7,neg_neg,zpow_neg,power_residue u hu k]

theorem norm_residue (i j r k : ℤ) :
    tripleNorm i k j k r (-k) = tripleNorm i (k%6) j (k%6) r (-(k%6)) ∧
    tripleNorm i k j (-k) r k = tripleNorm i (k%6) j (-(k%6)) r (k%6) ∧
    tripleNorm i (-k) j k r k = tripleNorm i (-(k%6)) j (k%6) r (k%6) := by
  obtain ⟨a,b⟩ := diag_residue root (by decide) k
  obtain ⟨c,d⟩ := diag_residue root⁻¹ (by decide) k
  simp only [tripleNorm,trip7,a,b,c,d,and_self]

theorem odd_residue {k : ℤ} (e : parity k= -1) : k%6=1 ∨ k%6=3 ∨ k%6=5 := by
  unfold parity at e
  split at e <;> omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
