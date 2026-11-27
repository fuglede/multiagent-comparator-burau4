import Statement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The four-strand unreduced Burau representation

The standard column convention here uses the local block `!![1 - t, t; 1, 0]`.
-/

namespace Burau4.Unreduced

open Gen

noncomputable section

abbrev UMat := Matrix (Fin 4) (Fin 4) R

/-- The unreduced generator, with the indicated block on neighboring coordinates. -/
def genMatrix : Gen → UMat
  | s1 => !![1 - t, t, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  | s2 => !![1, 0, 0, 0; 0, 1 - t, t, 0; 0, 1, 0, 0; 0, 0, 0, 1]
  | s3 => !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1 - t, t; 0, 0, 1, 0]

private theorem genMatrix_det (g : Gen) : (genMatrix g).det = -t := by
  cases g <;>
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four] <;>
    simp [genMatrix, Matrix.det_fin_three, Fin.succAbove, Fin.succ, Fin.castSucc]

private def genUnit (g : Gen) : UMatˣ :=
  Matrix.GeneralLinearGroup.mk'' (genMatrix g) (by
    rw [genMatrix_det]
    exact (LaurentPolynomial.isUnit_T (R := ℤ) 1).neg)

@[simp] private theorem genUnit_val (g : Gen) : (genUnit g).val = genMatrix g := rfl

private theorem relation12 :
    genUnit s1 * genUnit s2 * genUnit s1 = genUnit s2 * genUnit s1 * genUnit s2 := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [genMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem relation23 :
    genUnit s2 * genUnit s3 * genUnit s2 = genUnit s3 * genUnit s2 * genUnit s3 := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [genMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem relation13 : genUnit s1 * genUnit s3 = genUnit s3 * genUnit s1 := by
  apply Units.ext
  simp [genMatrix]

/-- The unreduced Burau representation in the column convention above. -/
def rho : Braid →* UMatˣ := lift genUnit relation12 relation23 relation13

@[simp] theorem rho_sigma (g : Gen) : (rho (sigma g)).val = genMatrix g := by
  simp [rho]

end
end Burau4.Unreduced
