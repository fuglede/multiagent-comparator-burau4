import Proofs.QuaternionGauge

/-! Initial coefficients in the ramified parameter add under products
at fixed positive order and take matrix brackets under commutators. -/
namespace Burau4.QuaternionCover
open NormalizedReflectionFrame
open scoped commutatorElement
noncomputable section

def bracket (A B : Mat) : Mat := A*B - B*A

variable {x y : F} {m n : ℕ} {A B : Mat}

private def down : Large →+* Mat := reduce.mapMatrix (m := Fin 3)

private theorem Term.base (hx : Term x m A) (hm : 0 < m) : down (gauge x) = 1 := by
  obtain ⟨X,h,_⟩ := hx
  rw [h,map_add,map_one,add_eq_left]
  apply Matrix.ext
  intro i j
  change reduce (root ^ m * X i j) = 0
  rw [map_mul,map_pow,reduce_root,zero_pow hm.ne',zero_mul]

private theorem Term.back (hx : Term x m A) (hm : 0 < m) : down (gauge x⁻¹) = 1 := by
  have he : down (gauge x) * down (gauge x⁻¹) = 1 := by
    rw [← map_mul,← map_mul,mul_inv_cancel,map_one,map_one]
  rwa [hx.base hm,one_mul] at he

theorem Term.mul (hx : Term x n A) (hy : Term y n B) (hn : 0 < n) :
    Term (x*y) n (A+B) := by
  have h := hy.base hn
  obtain ⟨X,he,hX⟩ := hx
  obtain ⟨Y,hf,hY⟩ := hy
  refine ⟨X*gauge y+Y,?_,?_⟩
  · rw [map_mul,he,add_mul,one_mul,smul_mul_assoc,smul_add]
    conv_lhs => lhs; rw [hf]
    rw [add_assoc,add_comm (root^n • Y)]
  · change down (X*gauge y+Y) = _
    rw [map_add,map_mul,h,mul_one]
    exact congrArg₂ (· + ·) hX hY

theorem Term.inv (hx : Term x n A) (hn : 0 < n) : Term x⁻¹ n (-A) := by
  have h := hx.back hn
  obtain ⟨X,he,hX⟩ := hx
  refine ⟨-(X*gauge x⁻¹),?_,?_⟩
  · have hh : gauge x * gauge x⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
    rw [he,add_mul,one_mul,smul_mul_assoc] at hh
    rw [smul_neg,← sub_eq_add_neg,eq_sub_iff_add_eq]
    exact hh
  · change down (-(X*gauge x⁻¹)) = _
    rw [map_neg,map_mul,h,mul_one]
    exact congrArg Neg.neg hX

private theorem leading (X Y : Large) (m n : ℕ) :
    (1+root^m • X)*(1+root^n • Y) - (1+root^n • Y)*(1+root^m • X) =
    root^(m+n) • (X*Y - Y*X) := by
  rw [pow_add]
  simp only [add_mul,mul_add,mul_one,one_mul,smul_mul_assoc,mul_smul_comm,
    smul_sub,smul_add,smul_smul,mul_comm (root^n) (root^m)]
  rw [← add_assoc,← add_assoc,add_right_comm (1 : Large) (root^m • X),add_sub_add_left_eq_sub]

theorem Term.comm (hx : Term x m A) (hy : Term y n B) (hm : 0 < m) (hn : 0 < n) :
    Term ⁅x,y⁆ (m+n) (bracket A B) := by
  have hh : down (gauge (x⁻¹*y⁻¹)) = 1 := by
    rw [map_mul,map_mul,hx.back hm,hy.back hn,mul_one]
  obtain ⟨X,he,hX⟩ := hx
  obtain ⟨Y,hf,hY⟩ := hy
  refine ⟨(X*Y-Y*X)*gauge (x⁻¹*y⁻¹),?_,?_⟩
  · rw [← smul_mul_assoc,← leading,← he,← hf,sub_mul,← map_mul,← map_mul,← map_mul,← map_mul,
      show y*x*(x⁻¹*y⁻¹) = 1 by group, map_one,add_sub_cancel,
      commutatorElement_def,mul_assoc (x*y)]
  · change down _ = _
    change down X = A at hX
    change down Y = B at hY
    rw [map_mul,hh,mul_one,map_sub,map_mul,map_mul,hX,hY,bracket]

theorem Term.zero (hx : Term x n A) (h : rho (foldFree x) = 1) : A = 0 := by
  obtain ⟨X,he,rfl⟩ := hx
  rw [gauge_eq_one h,eq_comm,add_eq_left] at he
  have hz : X = 0 := by
    apply Matrix.ext
    intro i j
    exact regular_pow n (congrArg (fun Z : Large => Z i j) he)
  rw [hz]
  exact map_zero down

end
end Burau4.QuaternionCover
