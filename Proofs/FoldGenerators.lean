import Statement.Fold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The folding basis and its Burau matrices in the column-vector convention. -/

namespace Burau4

open Gen

private noncomputable abbrev u : R := LaurentPolynomial.T (-1)

private theorem param_inverse : t * u = 1 := by
  change LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) = (1 : R)
  rw [← LaurentPolynomial.T_add]
  exact LaurentPolynomial.T_zero

private theorem param_inverse₂ : t * (LaurentPolynomial.T (-2) : R) = u := by
  change LaurentPolynomial.T 1 * LaurentPolynomial.T (-2) = LaurentPolynomial.T (-1)
  rw [← LaurentPolynomial.T_add]
  rfl

private theorem rho_foldA : (rho foldA).val = foldMatrix false := by
  have h : foldMatrix false * (rho (sigma s1)).val = (rho (sigma s3)).val := by
    simp only [rho_sigma]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [genMatrix, foldMatrix, Matrix.mul_apply, Fin.sum_univ_three,
        param_inverse, mul_comm u t]
  calc
    (rho foldA).val = (rho (sigma s3)).val * ((rho (sigma s1))⁻¹).val := by simp [foldA]
    _ = foldMatrix false := by rw [← h, mul_assoc]; simp only [Units.mul_inv, mul_one]

private theorem rho_foldB : (rho foldB).val = foldMatrix true := by
  have h : (rho (sigma s2)).val * foldMatrix false = foldMatrix true * (rho (sigma s2)).val := by
    simp only [rho_sigma]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [genMatrix, foldMatrix, Matrix.mul_apply, Fin.sum_univ_three,
        param_inverse, param_inverse₂, mul_comm u t, mul_comm (LaurentPolynomial.T (-2) : R) t] <;> ring
  simp only [foldB, map_mul, map_inv, Units.val_mul, rho_foldA]
  rw [h, mul_assoc]
  simp only [Units.mul_inv, mul_one]

/-- The images of both free generators as explicit Laurent matrices. -/
theorem rho_foldFree_of (i : Bool) :
    (rho (foldFree (FreeGroup.of i))).val = foldMatrix i := by
  cases i <;> simp [rho_foldA, rho_foldB]

end Burau4
