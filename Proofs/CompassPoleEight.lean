import Proofs.CompassPoleCalculation

/-! The eight residual sign and order choices all have a zero at one of the sixth roots. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


theorem short_zero {i j k l : ℤ} (hi : i ≠ 0) (ho : i ≠ 1)
    (p : k*penalty i + l*penalty j = 0) (h : Short i k j l) :
    corner7 root i k j l = 0 ∨ corner7 root⁻¹ i k j l = 0 := by
  have he : i= -2 ∧ j= -1 ∨ i= -1 ∧ j= -2 ∨ i=2 ∧ j=3 ∨ i=3 ∧ j=2 := by
    unfold Short at h
    omega
  have hk : k= -3 ∧ l=1 ∨ k= -1 ∧ l=3 ∨ k=1 ∧ l= -3 ∨ k=3 ∧ l= -1 := by
    unfold Short at h; omega
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    first | (exfalso; exact (by decide : ¬ _) p) | decide

theorem short_no {i j k l : ℤ} (hi : i ≠ 0) (ho : i ≠ 1)
    (p : k*penalty i + l*penalty j = 0) (h : Short i k j l) :
    ¬ accepts (vec (generator i k*generator j l)) := by
  intro e
  have h₁ : Sixth root := by unfold Sixth; decide
  have h₂ : Sixth root⁻¹ := by unfold Sixth; decide
  exact (short_zero hi ho p h).elim (nonzero7 h₁ e) (nonzero7 h₂ e)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
