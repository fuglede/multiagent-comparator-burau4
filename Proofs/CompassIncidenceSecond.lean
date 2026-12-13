import Proofs.CompassIncidenceBias

/-! Second derivatives for conjugates of arbitrary powers of the axis. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Matrix Seven

def Q (x : F2) := (X x).map (mom 2)
def lastCoord : Mat := diagonal ![0,0,1]

theorem Q_mul (x y : F2) :
    Q (x*y) = Q x*V y + (2:ℕ) • (D x*D y) + V x*Q y := by
  ext i j
  rw [two_smul]
  simp [Q,X_mul,V,D,value,slope,Matrix.mul_apply,Fin.sum_univ_three,second_mul]
  ring

def Balanced (x : F2) :=
  (2:ℕ) • D x = lastCoord * V x - V x * lastCoord

theorem Balanced.mul {x y : F2} (a : Balanced x) (b : Balanced y) : Balanced (x*y) := by
  rw [Balanced,D_mul,V_mul,smul_add,← smul_mul_assoc,← mul_smul_comm]
  rw [show (2:ℕ) • D x = _ from a,show (2:ℕ) • D y = _ from b,sub_mul,mul_sub]
  simp only [mul_assoc]
  abel

theorem cross_balanced : Balanced crossGen := by
  rw [Balanced,cross_V.1,D,cross_X.1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.vecMul,dotProduct,slope,refl,exch,L,lastCoord,B,C',P,Sides.S,Matrix.mul_apply,Fin.sum_univ_three,
      (moments_mul _ _).2,mom_t,m_zero,m_one]

theorem Balanced.inv {x : F2} (h : Balanced x) : Balanced x⁻¹ := by
  have he := D_mul x x⁻¹
  rw [mul_inv_cancel,D_one] at he
  have hh : V x * V x⁻¹ = 1 := by rw [← V_mul,mul_inv_cancel,V_one]
  have hi : V x⁻¹ * V x = 1 := by rw [← V_mul,inv_mul_cancel,V_one]
  unfold Balanced
  apply_fun (V x * ·) using (show Function.Injective (V x * ·) from by
    intro A B e; simpa only [← mul_assoc,hi,one_mul] using congrArg (V x⁻¹ * ·) e)
  dsimp only
  rw [mul_smul_comm,← (neg_eq_iff_add_eq_zero.mpr he.symm),smul_neg,← smul_mul_assoc,
    show (2:ℕ) • D x = _ from h,sub_mul,mul_sub,mul_assoc lastCoord,hh,mul_one,← mul_assoc (V x) (V x⁻¹),hh,one_mul,
    neg_sub,mul_assoc]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
