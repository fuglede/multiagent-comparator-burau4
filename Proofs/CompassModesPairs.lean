import Proofs.CompassModesFamily

/-! A periodic family of pairs ranging over two different residues modulo three. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section


def levels (d : ℤ × Bool) : ℤ := 6*d.1 + (if d.2 then 2 else 0)

theorem pairs : Clusters (fun _ => four) levels (fun _ => 4) := by
  constructor
  · rintro ⟨i,a⟩ ⟨j,b⟩
    cases a <;> cases b <;> simp [levels,abs_eq_max_neg] <;> omega
  · exact fun _ _ _ => rfl
  · rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩
    cases a <;> cases b <;> cases c <;> simp [levels,abs_eq_max_neg] <;> omega
  · intro; decide
  intro; decide

theorem paired_family :
    Function.Injective ((rho.comp foldFree).comp (FreeGroup.lift fun d : ℤ × Bool =>
      crossGen^(-levels d) * axisGen^4 * crossGen^(levels d))) := by
  exact pairs.injective

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
