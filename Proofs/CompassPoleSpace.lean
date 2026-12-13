import Proofs.CompassPoleTag

/-! A normalized action preserving a Hermitian form of signature (2,1). -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open NormalizedReflectionFrame

def mult (n : ℤ) := atSix (T n)
def Z (x : F2) (n : ℤ) : Cusp.M := mult n • (X x).map atSix

theorem mult_add (m n : ℤ) : mult (m+n) = mult m*mult n := by
  rw [mult,T_add,map_mul]; rfl

theorem mult_zero : mult 0 = 1 := by rw [mult,T_zero,map_one]
theorem mult_star (n : ℤ) : Cusp.conj (mult n) = mult (-n) := by
  rw [mult,← at_bar,invert_T]; rfl

theorem Z_entry (x : F2) (n : ℤ) (i j : Fin 3) : Z x n i j = mult n*atSix (X x i j) := rfl
theorem Z_mul (x y : F2) (m n : ℤ) : Z (x*y) (m+n) = Z x m*Z y n := by
  rw [Z,Z,Z,X_mul,Matrix.map_mul,mult_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem Z_cancel (x : F2) (n : ℤ) : Z x⁻¹ (-n)*Z x n = 1 := by
  rw [← Z_mul,inv_mul_cancel,neg_add_cancel,Z,mult_zero,X_one,one_smul]
  simp

theorem Tag.corner {x : F2} {n : ℤ} (h : Tag x n) (e : accepts (vec x)) : Z x n 0 0 = 1 := by
  rw [Z_entry,mult,← map_mul]
  exact normalized_one n (unit_corner e) (congrArg (fun A : Mat => A 0 0) h.base) h.slope

theorem normalized_test {w : Walk} (h : accepts (vec (Y w))) : Z (Y w) (angle w) 0 0 = 1 :=
  (tag_word w).corner h

theorem twist_bar (f : R) : twist (invert f) = invert (twist f) := by
  induction f using LaurentPolynomial.induction_on with
  | h_C a =>
    have hc : LaurentPolynomial.C a = (a : R) := by simp
    simp [hc]
  | h_add h g => rw [map_add,map_add,map_add,map_add,h,g]
  | h_C_mul_T n a ih =>
    rw [T_add,← mul_assoc,map_mul,map_mul,ih]
    conv_rhs => rw [map_mul,map_mul]
    simp [xt,xu]
  | h_C_mul_T_Z n a ih =>
    rw [sub_eq_add_neg,T_add,← mul_assoc,map_mul,map_mul,ih]
    conv_rhs => rw [map_mul,map_mul]
    simp [xt,xu]

def coeff (i : Fin 3) : Eis := if i=2 then -1 else 1

theorem adjoint (x : F2) (n : ℤ) (i j : Fin 3) :
    coeff i * Z x⁻¹ (-n) i j = Cusp.conj (Z x n j i) * coeff j := by
  have h := (form_det x).1
  change MatrixAnisotropyBridge.adj invert.toRingEquiv (folded x).val *
    form * (folded x).val = form at h
  have ht := congrArg (· * (folded x⁻¹).val) h
  simp only [mul_assoc,← Units.val_mul,← map_mul,mul_inv_cancel,map_one,Units.val_one,mul_one] at ht
  have a := congrArg (fun M : M => M i j) ht.symm
  simp only [form,MatrixAnisotropyBridge.adj,diagonal_mul,mul_diagonal] at a
  have hs : atSix (twist LaurentNorm.s) = -1 := by
    change atSix (twist (T 1 + T (-1))) = _
    rw [map_add,xt,xu,map_add,map_neg,map_neg,at_pos,at_neg]; ring
  have e := congrArg (fun f => atSix (twist f)) a
  simp only [map_mul] at e
  rw [Z_entry,Z_entry,map_mul,mult_star,mul_left_comm,mul_assoc]
  apply congrArg (mult (-n)*·)
  simp only [coeff,X,Matrix.map_apply]
  fin_cases i <;> fin_cases j <;> simpa [hs,twist_bar,at_bar] using e

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
