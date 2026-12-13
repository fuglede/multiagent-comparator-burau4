import Proofs.CompassVertexWitness

/-! The first surviving matrix after any number of divisions by z minus one. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Matrix Seven

structure Layer (x : F2) (n : ℕ) (A : Mat) : Prop where
  base : V x = 1
  lift : ∃ W : M, X x - 1 = delta^n • W ∧ value W = A

theorem layer_one {x : F2} (hx : V x = 1) : Layer x 1 (D x) := by
  have hd (i j : Fin 3) : delta ∣ (X x - 1) i j := by
    rw [delta_iff,Matrix.sub_apply,map_sub,sub_eq_zero]
    exact congrArg (fun A : Mat => A i j) (hx.trans value_one.symm)
  choose w hw using hd
  let W : M := Matrix.of w
  have he : X x - 1 = delta^1 • W := by rw [pow_one]; exact Matrix.ext hw
  refine ⟨hx,W,he,?_⟩
  have h : slope (X x - 1) = D x := by
    have hu : slope (X x - 1) = slope (X x) - slope 1 := by ext i j; simp [slope]
    rw [hu,slope_one,sub_zero]; rfl
  rw [← h,he,pow_one]
  ext i j
  simp [slope,value,(moments_mul _ _).2,delta,mom_t,m_zero,m_one]

def bracket (u x : F2) := u*x*u⁻¹*x⁻¹

private theorem factor (u x : F2) :
    X (bracket u x) - 1 =
    ((X u-1)*(X x-1) - (X x-1)*(X u-1)) * X u⁻¹ * X x⁻¹ := by
  have e : (X u-1)*(X x-1) - (X x-1)*(X u-1) = X u*X x-X x*X u := by
    simp only [sub_mul,mul_sub,mul_one,one_mul]
    abel
  rw [e,sub_mul,sub_mul,← X_mul,← X_mul,← X_mul,← X_mul,← X_mul,← X_mul,
      mul_inv_cancel_right,mul_inv_cancel,X_one]
  rfl

theorem V_inv {x : F2} (hx : V x=1) : V x⁻¹=1 := by
  rw [← one_mul (V x⁻¹),← hx,← V_mul,mul_inv_cancel,V_one,hx]



theorem Layer.step {x u : F2} {n : ℕ} {A : Mat} (h : Layer x n A) (hu : V u = 1) :
    Layer (bracket u x) (n+1) (D u * A - A * D u) := by
  obtain ⟨W,hw,a⟩ := h.lift
  obtain ⟨U,hu',b⟩ := (layer_one hu).lift
  refine ⟨by simp only [bracket,V_mul,h.base,hu,V_inv hu,V_inv h.base,one_mul],
    (U*W-W*U) * X u⁻¹ * X x⁻¹,?_,?_⟩
  · rw [factor,hw,hu',pow_one,pow_succ]
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm delta,
      ← smul_sub]
  · have e : value (U*W-W*U) = value (U*W) - value (W*U) := by ext i j; simp [value]
    rw [value_mul,value_mul,e,value_mul,value_mul,a,b]
    change _ * V u⁻¹ * V x⁻¹ = _
    rw [V_inv hu,V_inv h.base,mul_one,mul_one]

theorem Layer.column {x : F2} {n : ℕ} {A : Mat} (h : Layer x n A) :
    ∃ r : R, r ≠ 0 ∧ ∃ y z : R, X x 1 0 = r*y ∧ X x 2 0 = r*z ∧
      mom 0 y = A 1 0 ∧ mom 0 z = A 2 0 := by
  obtain ⟨W,hw,rfl⟩ := h.lift
  refine ⟨delta^n,pow_ne_zero _ delta_ne,W 1 0,W 2 0,?_,?_,rfl,rfl⟩
  · simpa using congrArg (fun M : M => M 1 0) hw
  · simpa using congrArg (fun M : M => M 2 0) hw
end
end Burau4.Compass.Signal.Band.Spectrum
