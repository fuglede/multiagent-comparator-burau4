import Proofs.CompassVertexGap

/-! Factor paired words as alternating diagonal matrices and a fixed reflection. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Matrix

def blocks : List ℤ → M
  | [] => 1
  | i::l => diagonalStep i * (refl * blocks l)

theorem color_matrix (i : ℤ) :
    X (color true ^ i) = refl * diagonalStep i * refl := by
  have he : exch * diagonalStep (-i) * exch = diagonalStep i := by
    apply Matrix.ext; intro j k
    fin_cases j <;> fin_cases k <;>
      simp [Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMul,dotProduct,exch,diagonalStep]
  rw [color_true,generator,zpow_neg_one,zpow_one,X_mul,X_mul,axis_matrix,cross_X.1,cross_X.2,
    ← mul_assoc, mul_assoc refl exch, mul_assoc refl,he]

theorem Paired.matrix {l : List Letter} (h : Paired l) : X (prod l) = blocks (runs l) := by
  induction h with
  | nil => exact X_one
  | @step l i j hi hj _ ih =>
    rw [prod_cons,prod_cons,X_mul,X_mul,color_matrix,show color false = axisGen from rfl,
      axis_matrix,ih]
    simp only [runs,List.map_cons,blocks,mul_assoc]

theorem blocks_line (w : List ℤ) : blocks w 0 0 = T (-w.sum) := by
  induction w with
  | nil => simp [blocks]
  | cons i l ih =>
    rw [blocks,diagonalStep,diagonal_mul,Matrix.mul_apply,Fin.sum_univ_three]
    change T (-i) * (1 * blocks l 0 0 + 0 * _ + 0 * _) = _
    rw [ih,one_mul,zero_mul,zero_mul,add_zero,add_zero,← T_add,List.sum_cons,neg_add]

end
end Burau4.Compass.Signal.Band.Spectrum
