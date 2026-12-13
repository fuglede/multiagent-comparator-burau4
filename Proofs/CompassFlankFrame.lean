import Proofs.CompassFlankCollapse

/-! The nearest two labels are related by conjugation by the transverse reflection. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def W (k : ℤ) := X (generator (-1) k)

theorem left_frame (k : ℤ) : W k = exch*refl*diagonalStep k*(refl*exch) := by
  rw [W,generator,neg_neg,zpow_one,zpow_neg_one,X_mul,X_mul,axis_matrix,cross_X.1,cross_X.2]

theorem right_frame (k : ℤ) : X (generator 2 k) = refl * W (-k) * refl := by
  have he : exch * diagonalStep k * exch = diagonalStep (-k) := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMul,dotProduct,exch,diagonalStep]
  rw [generator,zpow_neg,zpow_ofNat,pow_two,_root_.mul_inv_rev,X_mul,X_mul,X_mul,X_mul,
    axis_matrix,cross_X.1,cross_X.2,left_frame,← he]
  simp only [mul_assoc]

theorem refl_sq : refl*refl=1 := by
  have h : exch*exch=1 := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [exch,Matrix.mul_apply,Fin.sum_univ_three]
  have t := X_mul crossGen⁻¹ crossGen
  rw [inv_mul_cancel,X_one,cross_X.1,cross_X.2,mul_assoc,← mul_assoc exch,h,one_mul] at t
  exact t.symm

theorem W_entries (k : ℤ) :
    W k 0 0 = corner k ∧ W k 1 0 = 0 ∧ W k 2 0 = jump k ∧
    W k 1 1 = T (-k) ∧ W k 1 2 = 0 ∧ W k 2 1 = 0 ∧ W k 2 2 = bottom k := by
  have b : B 0*C' 0 = 1-P*P := by rw [bc,sub_self,T_zero,mul_one,J]
  have e : (T k:R)*T (-k) = 1 := by rw [← T_add,add_neg_cancel,T_zero]
  rw [left_frame]
  simp [Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMul,dotProduct,refl,exch,diagonalStep,
    jump,bottom,corner]
  constructor
  · linear_combination b
  constructor
  · ring
  · linear_combination T k*b - P*P*e

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
