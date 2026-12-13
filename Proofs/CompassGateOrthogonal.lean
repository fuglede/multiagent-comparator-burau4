import Proofs.CompassGateCriterion

/-! Orthogonality of two orbit lines is symmetric. Their heights differ by one. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open NormalizedReflectionFrame

def Orthogonal (x : F2) := X x 0 0 = 0

theorem inverse_corner (x : F2) : X x⁻¹ 0 0 = invert (X x 0 0) := by
  have h := (form_det x).1
  change MatrixAnisotropyBridge.adj invert.toRingEquiv (folded x).val *
    form * (folded x).val = form at h
  have ht := congrArg (· * (folded x⁻¹).val) h
  simp only [mul_assoc,← Units.val_mul,← map_mul,mul_inv_cancel,map_one,Units.val_one,mul_one] at ht
  have a := congrArg (fun M : M => M 0 0) ht.symm
  simp [form,MatrixAnisotropyBridge.adj] at a
  simpa [X,Pole.twist_bar] using congrArg twist a

theorem Orthogonal.inv {x : F2} (h : Orthogonal x) : Orthogonal x⁻¹ := by
  rw [Orthogonal,inverse_corner,h,map_zero]

theorem corner_zero (x : F2) : zero (crossGen*x) ↔ Orthogonal x := by
  simp [zero,Orthogonal,X_mul,cross_X.1,Matrix.mul_apply,Fin.sum_univ_three,exch,refl]

def Faces (x : F2) := V (crossGen*x)=1

theorem faces_iff (x : F2) : Faces x ↔ V x=V crossGen⁻¹ := by
  constructor
  · intro h
    have := V_mul crossGen⁻¹ (crossGen*x)
    rw [inv_mul_cancel_left,h,mul_one] at this
    exact this
  intro t
  rw [Faces,V_mul,t,← V_mul,mul_inv_cancel,V_one]

theorem facing {x : F2} (h : V x=V crossGen) : Faces x⁻¹ := by
  rw [Faces,V_mul,← h,← V_mul,mul_inv_cancel,V_one]

theorem Orthogonal.choose {x : F2} (h : Orthogonal x) :
    Faces x ∨ Faces x⁻¹ := by
  obtain ⟨j,t⟩ := power_value x
  have e : V x 0 0 = 0 := (congrArg (mom 0) h).trans (map_zero _)
  rw [t,(first_col j).1] at e
  have r : j= -1 ∨ j=1 := by
    have q : (j+1)*(j-1)=0 := by linear_combination -e
    rcases mul_eq_zero.mp q with a|a <;> omega
  rcases r with rfl|rfl
  · left; rw [faces_iff,t,powerB,zpow_neg_one]
  · right; apply facing; rw [t,powerB,zpow_one]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
