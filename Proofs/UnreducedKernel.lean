import Statement.Unreduced
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The kernel of unreduced Burau

Over the fraction field, unreduced Burau is a direct sum of the challenge
representation and the trivial line. The proof checks an explicit change of
basis and descends the kernel comparison to the integral Laurent ring.
-/

namespace Burau4.Unreduced

open Gen

noncomputable section

private def block (A : M) : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) R :=
  Matrix.fromBlocks A 0 0 1

private def extendReduced : M →* UMat where
  toFun A := Matrix.reindexRingEquiv R finSumFinEquiv (block A)
  map_one' := by simp [block, Matrix.fromBlocks_one]
  map_mul' A B := by
    rw [← map_mul]
    simp [block, Matrix.fromBlocks_multiply]

private theorem extendReduced_injective : Function.Injective extendReduced := by
  intro A B h
  have hBlocks := (Matrix.reindexRingEquiv R finSumFinEquiv).injective h
  exact congrArg Matrix.toBlocks₁₁ hBlocks

/-- The first three columns span the kernel of `(1,t,t²,t³)` over the
fraction field. They are scaled consecutive differences with a common scale
chosen to keep every entry polynomial. The last column is the fixed vector. -/
private def basisMatrix : UMat :=
  !![-t ^ 3, 0, 0, 1; t ^ 2, -t ^ 2, 0, 1; 0, t, -t, 1; 0, 0, 1, 1]

private theorem basisMatrix_det : basisMatrix.det = -(t ^ 3) * (1 + t + t ^ 2 + t ^ 3) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [basisMatrix, Matrix.det_fin_three, Fin.succAbove, Fin.succ, Fin.castSucc]
  ring

private def atOne : R →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) 1

private theorem atOne_t : atOne t = 1 := by
  change LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (LaurentPolynomial.T (1 : ℕ)) = 1
  rw [LaurentPolynomial.eval₂_T_n]
  simp

private theorem basisMatrix_det_ne_zero : basisMatrix.det ≠ 0 := by
  intro h
  have h' := congrArg atOne h
  norm_num [basisMatrix_det, atOne_t] at h'

private abbrev K := FractionRing R
private def extendScalars : R →+* K := algebraMap R K

private def basisUnit : (Matrix (Fin 4) (Fin 4) K)ˣ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (extendScalars.mapMatrix basisMatrix) (by
    rw [← RingHom.map_det]
    simpa [extendScalars] using
      (IsFractionRing.injective R K).ne basisMatrix_det_ne_zero)

private theorem split_zero : (finSumFinEquiv (m := 3) (n := 1)).symm 0 = Sum.inl 0 := rfl
private theorem split_one : (finSumFinEquiv (m := 3) (n := 1)).symm 1 = Sum.inl 1 := rfl
private theorem split_two : (finSumFinEquiv (m := 3) (n := 1)).symm 2 = Sum.inl 2 := rfl
private theorem split_three : (finSumFinEquiv (m := 3) (n := 1)).symm 3 = Sum.inr 0 := rfl

private theorem extendReduced_gen (g : Gen) :
    genMatrix g * basisMatrix = basisMatrix * extendReduced (Burau4.genMatrix g) := by
  cases g <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [genMatrix, Burau4.genMatrix, basisMatrix, extendReduced, block, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.reindex_apply, Matrix.fromBlocks,
      split_zero, split_one, split_two, split_three] <;> ring

private abbrev scalarMap : UMatˣ →* (Matrix (Fin 4) (Fin 4) K)ˣ :=
  Matrix.GeneralLinearGroup.map extendScalars

private theorem conjugacy : scalarMap.comp rho =
    (MulAut.conj basisUnit).toMonoidHom.comp
      (scalarMap.comp ((Units.map extendReduced).comp Burau4.rho)) := by
  apply Burau4.hom_ext
  intro g
  change scalarMap (rho (sigma g)) = basisUnit *
    scalarMap (Units.map extendReduced (Burau4.rho (sigma g))) * basisUnit⁻¹
  apply eq_mul_inv_of_mul_eq
  apply Units.ext
  change extendScalars.mapMatrix (rho (sigma g)).val *
    extendScalars.mapMatrix basisMatrix = extendScalars.mapMatrix basisMatrix *
      extendScalars.mapMatrix (extendReduced (Burau4.rho (sigma g)).val)
  rw [rho_sigma, Burau4.rho_sigma, ← map_mul, ← map_mul, extendReduced_gen]

private theorem scalarMap_injective : Function.Injective scalarMap := by
  intro A B h
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  apply IsFractionRing.injective R K
  exact congrArg (fun u : (Matrix (Fin 4) (Fin 4) K)ˣ => u.val i j) h

/-- A braid has identity unreduced Burau matrix exactly when its challenge
reduced Burau matrix is the identity. -/
theorem rho_eq_one_iff (b : Braid) : rho b = 1 ↔ Burau4.rho b = 1 := by
  have h := DFunLike.congr_fun conjugacy b
  change scalarMap (rho b) = MulAut.conj basisUnit
    (scalarMap (Units.map extendReduced (Burau4.rho b))) at h
  constructor
  · intro hb
    rw [hb, map_one] at h
    have ht := (MulAut.conj basisUnit).injective (h.symm.trans (map_one _).symm)
    rw [← map_one scalarMap] at ht
    have hr := scalarMap_injective ht
    rw [← map_one (Units.map extendReduced)] at hr
    exact (Units.map_injective extendReduced_injective) hr
  · intro hb
    apply scalarMap_injective
    simp [h, hb]


end
end Burau4.Unreduced
