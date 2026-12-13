import Proofs.CompassGateCore

/-! A triangular matrix in either vertex subgroup comes from the common axis. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open NormalizedReflectionFrame

def diag (x : F2) := X x = diagonal fun i => X x i i

theorem col_pair (x : F2) (j : Fin 3) (hj : j≠2) :
    invert (X x 0 j)*X x 0 2 + invert (X x 1 j)*X x 1 2 +
      invert (X x 2 j)*Sides.S*X x 2 2 = 0 := by
  have h := (form_det x).1
  change MatrixAnisotropyBridge.adj invert.toRingEquiv (folded x).val *
    form * (folded x).val = form at h
  have e := congrArg (fun A : M => A j 2) h
  simp [form,MatrixAnisotropyBridge.adj,Matrix.mul_apply,Fin.sum_univ_three,hj] at e
  have hs : twist LaurentNorm.s=Sides.S := by
    change twist (T 1+T (-1))=_
    rw [map_add,xt,xu]; rfl
  have a := congrArg twist e
  simpa [X,hs,Pole.twist_bar] using a

theorem right_diag {x : F2} (h : x ∈ H) (e : X x 1 2=0) : diag x := by
  have v := vertex_of_mem h
  have c := col_pair x 1 (by decide)
  have he : mom 0 (X x 2 2) = 1 := congrArg (fun A : Mat => A 2 2) v.base
  have hn : X x 2 2 ≠ 0 := by intro a; simp [a] at he
  have hs : Sides.S ≠ 0 := by
    intro b
    have := congrArg (mom 0) b
    simp [Sides.S,mom_t] at this
  have z : X x 2 1=0 := by simpa [v.top.2,e,hs,hn] using c
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [v.top.1,v.top.2,v.side.1,v.side.2,z,e]

theorem Left.entries {x : F2} (h : Left x) : X x 0 1=0 ∧ X x 1 2=0 ∧ X x 2 1=0 := by
  let f := crossGen⁻¹*x*crossGen
  have v := vertex_of_mem (show f∈H from h)
  rw [show x = crossGen*f*crossGen⁻¹ by unfold f; group,X_mul,X_mul,cross_X.1,cross_X.2]
  simp [Matrix.mul_apply,Fin.sum_univ_three,exch,refl,Matrix.vecMul,dotProduct,
    v.top.1,v.top.2,v.side.1,v.side.2]


theorem Left.diagonal {x : F2} (h : Left x) (e : X x 2 0=0) : diag x := by
  obtain ⟨a,b,c⟩ := h.entries
  have v : V x=1 := by
    have t := (vertex_of_mem (show crossGen⁻¹*x*crossGen∈H from h)).base
    rw [show x=crossGen*(crossGen⁻¹*x*crossGen)*crossGen⁻¹ by group,
      V_mul,V_mul,t,mul_one,← V_mul,mul_inv_cancel,V_one]
  have z : X x 0 2=0 := by
    simpa [e,h.zero,nonzero_of_base v] using col_pair x 0 (by decide)
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [h.zero,a,b,c,z,e]

theorem left_axis (k : ℤ) : Left (axisGen^k) := by
  rw [left_iff,other,map_zpow,shear_a]
  group

theorem Left.axis {x : F2} (h : Left x) (e : X x 2 0=0) : x ∈ H := by
  obtain ⟨k,t⟩ := diagonal_axis (h.diagonal e)
  have f : crossGen⁻¹*x*crossGen=crossGen⁻¹*axisGen^k*crossGen := by
    apply inj_H h (left_axis k)
    rw [← folded_eq,X_mul,X_mul,t,← X_mul,← X_mul]
  rw [mul_left_inj,mul_right_inj] at f
  rw [f]; exact H.zpow_mem (color_mem false) k

theorem right_axis {x : F2} (h : x ∈ H) (e : X x 1 2=0) : Left x := by
  obtain ⟨k,t⟩ := diagonal_axis (right_diag h e)
  rw [inj_H h (H.zpow_mem (color_mem false) k) (folded_eq.mp t)]
  exact left_axis k
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
