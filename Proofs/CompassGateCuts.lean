import Proofs.CompassGateEquality

/-! An identity bounds the weight of each alternating interval by the complementary weight. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open NormalizedReflectionFrame

theorem inverse_bottom (x : F2) : X x⁻¹ 2 2 = invert (X x 2 2) := by
  have h := (form_det x).1
  change MatrixAnisotropyBridge.adj invert.toRingEquiv (folded x).val *
    form * (folded x).val = form at h
  have ht := congrArg (· * (folded x⁻¹).val) h
  simp only [mul_assoc,← Units.val_mul,← map_mul,mul_inv_cancel,map_one,Units.val_one,mul_one] at ht
  have a := congrArg (fun M : M => M 2 2) ht.symm
  simp [form,MatrixAnisotropyBridge.adj] at a
  have hs : LaurentNorm.s ≠ 0 := by
    intro e
    have := congrArg (mom 0) e
    change mom 0 (T 1 + T (-1)) = mom 0 0 at this
    simp [mom_t] at this
  have u := mul_left_cancel₀ hs (a.trans (mul_comm _ _))
  simpa [X,Pole.twist_bar] using congrArg twist u

theorem breadth_inv (x : F2) : breadth x⁻¹ = breadth x := by
  rw [breadth,breadth,inverse_bottom,width,width,
    show invert (invert (X x 2 2))=X x 2 2 by ext i; simp [invert_apply],add_comm]

variable {x y : F2} {i j h g k l : ℤ} {P Q : Prop}

theorem breadth_cut (a : rho (foldFree (x*axisGen^k*y*axisGen^l))=1) :
    breadth x = breadth y := by
  have e : rho (foldFree x) = rho (foldFree (axisGen^(-l)*y⁻¹*axisGen^(-k))) := by
    apply mul_inv_eq_one.mp
    rw [← map_inv,← map_mul,← map_inv,← map_mul]
    rw [show x*(axisGen^(-l)*y⁻¹*axisGen^(-k))⁻¹ = x*axisGen^k*y*axisGen^l by
      rw [zpow_neg,zpow_neg]; group]
    exact a
  have t := congrArg (fun A : M => width (A 2 2)) (rho_eq.mpr e)
  exact t.trans ((breadth_axis _ _ _).trans (breadth_inv y))

theorem Spelling.cut (s : Spelling i x h P) (t : Spelling j y g Q)
    (a : rho (foldFree (x*axisGen^k*y*axisGen^l))=1) :
    (P → h ≤ g) ∧ (Q → g ≤ h) ∧ (h=g → (P ↔ Q)) := by
  have e := breadth_cut a
  obtain ⟨u,v⟩ := s.sharp
  obtain ⟨w,z⟩ := t.sharp
  rw [← v,← z,e]
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
