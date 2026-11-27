import Statement.Fold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Simultaneous change of basis to the two matrices of
Beridze–Bigelow–Traczyk, arXiv:1904.11730v3, equations (1) and (2). -/

namespace Burau4.CubePingPong

private noncomputable abbrev u : R := LaurentPolynomial.T (-1)

/-- The basis change has Laurent-unit determinant `-t⁻¹`. -/
noncomputable def basisChange : M :=
  !![u, 0, 0; 0, 1, 0; 0, 1, -1]

/-- The matrix denoted `B` by Beridze–Bigelow–Traczyk. -/
noncomputable def firstMatrix : M :=
  !![-u, 1, 0; 0, 1, 0; 0, 1, -t]

/-- The matrix denoted `A` by Beridze–Bigelow–Traczyk. -/
noncomputable def secondMatrix : M :=
  !![0, 0, -u; 0, -t, t - u; -1, 0, 1 - u]

theorem basisChange_det : basisChange.det = -u := by
  simp [basisChange, Matrix.det_fin_three]

theorem basisChange_isUnit : IsUnit basisChange := by
  apply (Matrix.isUnit_iff_isUnit_det basisChange).mpr
  rw [basisChange_det]
  exact (LaurentPolynomial.isUnit_T (R := ℤ) (-1)).neg

private theorem t_mul_u : t * u = 1 := by
  change LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) = (1 : R)
  rw [← LaurentPolynomial.T_add]
  exact LaurentPolynomial.T_zero

/-- The first folding matrix becomes the source's `B` after changing basis. -/
theorem foldMatrix_false_change :
    foldMatrix false * basisChange = basisChange * firstMatrix := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [foldMatrix, basisChange, firstMatrix, Matrix.mul_apply, Fin.sum_univ_three]

/-- The second folding matrix becomes the source's `A` after changing basis. -/
theorem foldMatrix_true_change :
    foldMatrix true * basisChange = basisChange * secondMatrix := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [foldMatrix, basisChange, secondMatrix, Matrix.mul_apply, Fin.sum_univ_three,
      t_mul_u, LaurentPolynomial.T_pow] <;> ring_nf
  exact (LaurentPolynomial.T_pow (R := ℤ) (-1) 2).symm

/-- The order-four turn from the Laurent matrix proof. -/
noncomputable def quarterTurn : M :=
  !![-1, 1, 0; -1, 0, 1; -1, 0, 0]

/-- The inverse of the order-four turn. -/
noncomputable def quarterTurnInv : M :=
  !![0, 0, -1; 1, 0, -1; 0, 1, -1]

theorem quarterTurn_mul_inv : quarterTurn * quarterTurnInv = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [quarterTurn, quarterTurnInv]

theorem quarterTurn_conj_first : quarterTurn * firstMatrix = secondMatrix * quarterTurn := by
  simp [quarterTurn, firstMatrix, secondMatrix]

end Burau4.CubePingPong
