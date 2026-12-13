import Proofs.CompassBeaconPlane

/-! Pairings of transported normals never vanish, and opposite directions are conjugate. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

open NormalizedReflectionFrame

def probe (x : F2) := normal ⬝ᵥ X x *ᵥ pole

theorem link_eq (x y : F2) : link x y=probe (x⁻¹*y) := by
  rw [link,line,point,← dotProduct_mulVec,mulVec_mulVec,← X_mul]; rfl

theorem probe_eq (x : F2) :
    probe x = X x 1 1*Sides.S + X x 1 2 + (X x 2 1*Sides.S + X x 2 2) := by
  simp [probe,normal,pole,mulVec,dotProduct,Fin.sum_univ_three]

theorem self_link (x : F2) : link x x=base := by
  rw [link_eq,inv_mul_cancel,probe_eq,X_one]
  simp [base,add_comm]

theorem link_ne (x y : F2) : link x y≠0 := by
  have t (w : F2) : mom 0 (probe w)= -1 := by
    obtain ⟨j,h⟩ := power_value w
    have e (i k : Fin 3) : mom 0 (X w i k) = powerB j i k :=
      congrArg (fun A : Mat => A i k) h
    rw [probe_eq]
    simp only [map_add,(moments_mul _ _).1,e,Sides.S,map_neg,mom_t,crossing_matrix]
    norm_num
    ring
  rw [link_eq]
  intro z
  have u := t (x⁻¹*y)
  simp [z] at u

theorem adjoint (x : F2) (i j : Fin 3) :
    invert (X x j i)*![1,1,Sides.S] j= ![1,1,Sides.S] i*X x⁻¹ i j := by
  have h := (form_det x).1
  change MatrixAnisotropyBridge.adj invert.toRingEquiv (folded x).val *
    form * (folded x).val = form at h
  have r := congrArg (fun A : M => A * (folded x⁻¹).val) h
  rw [mul_assoc,← Units.val_mul,← map_mul,mul_inv_cancel,map_one,Units.val_one,mul_one] at r
  have e := congrArg (fun A : M => A i j) r
  simp only [form,Matrix.mul_diagonal,Matrix.diagonal_mul,MatrixAnisotropyBridge.adj,
    Matrix.map_apply,Matrix.transpose_apply] at e
  have s : twist LaurentNorm.s=Sides.S := by
    change twist (T 1+T (-1))=_
    rw [map_add,xt,xu]; rfl
  have a := congrArg twist e
  fin_cases i <;> fin_cases j <;> simpa [X,s,Pole.twist_bar] using a



theorem probe_inv (x : F2) : probe x⁻¹=invert (probe x) := by
  have a := adjoint x 1 1
  have b := adjoint x 1 2
  have c := adjoint x 2 1
  have d := adjoint x 2 2
  simp at a b c d
  have s : Sides.S≠0 := by
    intro z
    have := congrArg (mom 0) z
    simp [Sides.S,mom_t] at this
  rw [mul_comm _ Sides.S] at d
  have t := mul_left_cancel₀ s d
  rw [probe_eq,probe_eq,map_add,map_add,map_add,map_mul,map_mul,bar_S]
  linear_combination -Sides.S*a - b - c - t

theorem link_bar (x y : F2) : link y x=invert (link x y) := by
  rw [link_eq,link_eq,← probe_inv, _root_.mul_inv_rev,inv_inv]
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
