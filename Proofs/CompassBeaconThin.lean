import Proofs.CompassBeaconDouble

/-! Rank at most one for the normalized displacement, allowing a common denominator. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {g h : F2} {k : ℤ}

theorem Thin.inv (t : Thin g k) : Thin g⁻¹ (-k) := by
  obtain ⟨s,p,u,w⟩ := t
  refine ⟨_,p,u,fun v => ?_⟩
  obtain ⟨a,e⟩ := w (move g⁻¹ (-k) v)
  rw [← move_mul,mul_inv_cancel,add_neg_cancel,move_one] at e
  exact ⟨-a,by rw [neg_smul,← e,← smul_neg,neg_sub]⟩

theorem Thin.conj (t : Thin g k) (h : F2) : Thin (h*g*h⁻¹) k := by
  obtain ⟨s,p,u,w⟩ := t
  refine ⟨_,p,X h *ᵥ u,fun v => ?_⟩
  obtain ⟨a,e⟩ := w (move h⁻¹ 0 v)
  have f := congrArg (fun z => X h *ᵥ z) e
  rw [mulVec_smul,mulVec_sub,mulVec_smul,← move_zero,← move_zero h (move h⁻¹ 0 v),
    ← move_mul,← move_mul,← move_mul,zero_add,add_zero,zero_add,mul_inv_cancel,move_one] at f
  exact ⟨a,f⟩

def Y (g : F2) (k : ℤ) : M := (T (2*k):R) • X g

theorem Y_action (g : F2) (k : ℤ) (v : Vec) : Y g k *ᵥ v=move g k v := by
  rw [Y,smul_mulVec]; rfl

theorem Y_det (g : F2) (k : ℤ) : (Y g k).det=T (6*k) := by
  rw [Y,det_smul,det_X,Fintype.card_fin,mul_one,pow_succ,pow_two,← T_add,← T_add,
    show 2*k+2*k+2*k=6*k by omega]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
