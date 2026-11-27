import Proofs.Determinant
import Statement.Permutation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The permutation at one and full-twist matrices used in kernel tests. -/

namespace Burau4

open Matrix
open Gen

private noncomputable def evalOne : R →+* ℤ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℤ) 1

private noncomputable def rhoAtOne : Braid →* (Matrix (Fin 3) (Fin 3) ℤ)ˣ :=
  (Matrix.GeneralLinearGroup.map evalOne).comp rho

/-- The four vectors obtained from (4 e_i-(1,1,1,1)) in the basis of
consecutive coordinate differences. -/
private def vertex : Fin 4 → Fin 3 → ℤ :=
  ![![3, 2, 1], ![-1, 2, 1], ![-1, -2, 1], ![-1, -2, -3]]

private theorem vertex_injective : Function.Injective vertex := by decide

private theorem vertex_action (b : Braid) (i : Fin 4) :
    (rhoAtOne b).val *ᵥ vertex i = vertex (permutation b i) := by
  let H : Subgroup Braid :=
    { carrier := {a | ∀ j, (rhoAtOne a).val *ᵥ vertex j = vertex (permutation a j)}
      one_mem' := by simp
      mul_mem' := by
        intro a c ha hc j
        simp only [map_mul, Units.val_mul, ← mulVec_mulVec, Equiv.Perm.mul_apply]
        rw [hc j, ha]
      inv_mem' := by
        intro a ha j
        have e := congrArg (rhoAtOne a)⁻¹.val.mulVec (ha ((permutation a)⁻¹ j))
        simpa [mulVec_mulVec] using e.symm }
  have hb : b ∈ H := by
    apply PresentedGroup.generated_by
    intro g j
    change ((rho (sigma g)).val.map evalOne) *ᵥ vertex j =
      vertex (permutation (sigma g) j)
    rw [rho_sigma]
    simp only [permutation_sigma]
    cases g <;> fin_cases j <;> funext k <;> fin_cases k <;>
      simp [genMatrix, vertex, genPermutation, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        evalOne, t, LaurentPolynomial.eval₂_T] <;> decide
  exact hb i

/-- Every braid in the integral Burau kernel is pure. -/
theorem permutation_eq_one_of_rho_eq_one {b : Braid} (hb : rho b = 1) :
    permutation b = 1 := by
  have h := congrArg (Matrix.GeneralLinearGroup.map (n := Fin 3) evalOne) hb
  have hAtOne : rhoAtOne b = 1 := by simpa [rhoAtOne] using h
  apply Equiv.ext
  intro i
  change permutation b i = i
  apply vertex_injective
  simpa [hAtOne] using (vertex_action b i).symm

/-- An integral kernel braid is pure and has zero signed Artin exponent sum. -/
theorem kernel_permutation_and_exponent_sum {b : Braid} (hb : rho b = 1) :
    permutation b = 1 ∧ (exponentSum b).toAdd = 0 :=
  ⟨permutation_eq_one_of_rho_eq_one hb, exponentSum_eq_zero_of_rho_eq_one hb⟩

/-- The full twist on the first three strands in the challenge convention. -/
theorem rho_three_strand_full_twist :
    (rho ((sigma s1 * sigma s2) ^ 3)).val =
      !![t ^ 3, 0, 1 - t; 0, t ^ 3, 1 - t ^ 2; 0, 0, 1] := by
  simp only [map_pow, map_mul, Units.val_pow_eq_pow_val, Units.val_mul, rho_sigma]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [genMatrix, pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The full twist on all four strands acts by the scalar (t^4). -/
theorem rho_four_strand_full_twist :
    (rho ((sigma s1 * sigma s2 * sigma s3) ^ 4)).val = t ^ 4 • (1 : M) := by
  simp only [map_pow, map_mul, Units.val_pow_eq_pow_val, Units.val_mul, rho_sigma]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [genMatrix, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

/-- The standard two-dimensional Burau matrices send the three-strand
full twist to the scalar `x^3`. -/
theorem three_strand_burau_full_twist {S : Type*} [CommRing S] (x : S) :
    ((!![-x, 1; 0, 1] : Matrix (Fin 2) (Fin 2) S) * !![1, 0; x, -x]) ^ 3 =
      x ^ 3 • (1 : Matrix (Fin 2) (Fin 2) S) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

end Burau4
