import Proofs.CompassVertexUnit

/-! A diagonal walk acts by a power of the axis. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven Matrix

private theorem diagonal_read {w : Walk} {d : Fin 3 → R}
    (h : run w = diagonal d) (he : d 0 * d 1 * d 2 = 1) :
    mom 0 (d 0) = 1 ∧ mom 0 (d 1) = 1 ∧ mom 0 (d 2) = 1 ∧
    mom 1 (d 0) = -mom 1 (d 1) ∧ mom 1 (d 2) = 0 := by
  have ht := low_run w
  rw [h] at ht
  simp [Low,read,probe] at ht
  have h₀ : mom 0 (d 0) = 1 := by omega
  have h₁ : mom 0 (d 1) = 1 := by omega
  have h₂ : mom 0 (d 2) = 1 := by omega
  have hd := congrArg (mom 1) he
  simp [(moments_mul _ _).2,(moments_mul _ _).1,h₀,h₁,h₂,m_one] at hd
  omega

theorem diagonal_run {w : Walk} {d : Fin 3 → R} (h : run w = diagonal d)
    (hd : (run w).det = 1) : ∃ k, run w = diagonalStep k := by
  rw [h,det_diagonal,Fin.prod_univ_three] at hd
  obtain ⟨u,v,z,h₀,h₂⟩ := diagonal_read h hd
  have e₀ := unit_formula (x := d 0) ⟨d 1*d 2,by rw [← mul_assoc,hd]⟩ u
  have e₁ := unit_formula (x := d 1) ⟨d 0*d 2,by rw [← mul_assoc,mul_comm (d 1),hd]⟩ v
  have e₂ := unit_formula (x := d 2) ⟨d 0*d 1,by rw [mul_comm,hd]⟩ z
  rw [h₀] at e₀
  rw [h₂,T_zero] at e₂
  refine ⟨mom 1 (d 1),?_⟩
  rw [h,diagonalStep]
  congr 1
  funext i
  fin_cases i
  · exact e₀
  · exact e₁
  · exact e₂



theorem diagonal_axis {x : F2} {d : Fin 3 → R} (h : X x = diagonal d) :
    ∃ k : ℤ, X x = X (axisGen ^ k) := by
  obtain ⟨w,j,he⟩ := collect x 0
  rw [zpow_zero,one_mul] at he
  let c : Fin 3 → R := fun i => d i * ![T (- -j),T (-j),1] i
  have hw : X (Signal.embed w) = diagonal c := by
    have e : x * axisGen^(-j) = Signal.embed w := by rw [he,zpow_neg,mul_inv_cancel_right]
    rw [← e,X_mul,h,axis_matrix,diagonalStep,diagonal_mul_diagonal]
  have hr : run w.toWord = diagonal c := by
    apply frame_left
    rw [← intertwine,FreeGroup.mk_toWord]
    change X (Signal.embed w) * frame = _
    rw [hw,frame,diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    funext i; exact mul_comm _ _
  obtain ⟨k,hk⟩ := diagonal_run hr (by rw [hr,← hw,det_X])
  refine ⟨k+j,?_⟩
  rw [he,zpow_add,X_mul,X_mul,hw,← hr,hk,axis_matrix k]
end
end Burau4.Compass.Signal.Band.Spectrum
