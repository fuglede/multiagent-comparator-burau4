import Proofs.OuterPairingHNN

/-! The signed height constrains turns in the actual Laurent orbit. -/

namespace Burau4.OrbitTurnHeight

open LaurentPolynomial Matrix
open NormalizedReflectionFrame (atMinus folded first_col_atMinus stableExponent)

private theorem atMinus_invert (x : R) : atMinus (invert x) = atMinus x := by
  induction x using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n a => simp [atMinus, eval₂_T, zpow_neg, ← inv_zpow]

private noncomputable abbrev col (w : FreeGroup Bool) : Fin 3 → R := (folded w).val.col 0

/-- At the negative unit, the pairing of any two actual orbit columns
is determined by their height difference. -/
theorem pairing_cols_atMinus (u v : FreeGroup Bool) :
    atMinus (OrthogonalPath.pairing ((folded u).val.col 0) ((folded v).val.col 0)) =
      1 - ((stableExponent v).toAdd - (stableExponent u).toAdd)^2 := by
  let h := (stableExponent u).toAdd
  let k := (stableExponent v).toAdd
  have hu (i : Fin 3) : atMinus ((folded u).val i 0) = (![1-h^2, 2*h-h^2, h^2-h] : Fin 3 → ℤ) i :=
    congrFun (first_col_atMinus u) i
  have hv (i : Fin 3) : atMinus ((folded v).val i 0) = (![1-k^2, 2*k-k^2, k^2-k] : Fin 3 → ℤ) i :=
    congrFun (first_col_atMinus v) i
  have hs : atMinus LaurentNorm.s = -2 := by
    norm_num [atMinus, LaurentNorm.s, eval₂_T]
  change atMinus (OrthogonalPath.pairing (col u) (col v)) = 1 - (k-h)^2
  simp [OrthogonalPath.pairing, NormalizedReflectionFrame.form, Fin.sum_univ_three,
    dotProduct, Matrix.mulVec_diagonal, atMinus_invert, hs, hu, hv]
  ring

/-- Along an actual two-edge path, a reversal has zero transverse
coefficient at the negative unit. A continuation has value two up to sign. -/
theorem turn_atMinus (u v : FreeGroup Bool) (d q : R)
    (hd : OrthogonalPath.pairing ((folded u).val.col 0) ((folded v).val.col 0) = d)
    (hn : LaurentNorm.scalar d + LaurentNorm.s * LaurentNorm.scalar q = 1) :
    let n := (stableExponent v).toAdd - (stableExponent u).toAdd
    (n = 0 → atMinus q = 0) ∧
      (n = 2 ∨ n = -2 → atMinus q = 2 ∨ atMinus q = -2) := by
  let n := (stableExponent v).toAdd - (stableExponent u).toAdd
  have hd' : atMinus d = 1 - n^2 := by
    rw [← hd, pairing_cols_atMinus]
  have hs : atMinus LaurentNorm.s = -2 := by
    norm_num [atMinus, LaurentNorm.s, eval₂_T]
  have h := congrArg atMinus hn
  simp only [map_add, map_mul, map_one, LaurentNorm.scalar, atMinus_invert, hs, hd'] at h
  change (n = 0 → _) ∧ (n = 2 ∨ n = -2 → _)
  refine ⟨?_, ?_⟩
  · intro h₀
    rw [h₀] at h
    have hq : atMinus q * atMinus q = 0 := by nlinarith only [h]
    exact mul_self_eq_zero.mp hq
  · intro hn
    have hn' : n^2 = 4 := by rcases hn with hn | hn <;> rw [hn] <;> norm_num
    rw [hn'] at h
    have hq : (atMinus q - 2) * (atMinus q + 2) = 0 := by nlinarith only [h]
    rcases mul_eq_zero.mp hq with hq | hq
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- A reversal is marked. Every window of four turns contains at least
two marks. In a balanced six-edge height cycle, these conditions force
at least four marked turns. -/
theorem four_marked_turns (positive marked : Fin 6 → Bool)
    (balance : ∑ i, (positive i).toNat = 3)
    (reversals : ∀ i, positive i ≠ positive (i+1) → marked i = true)
    (window : ∀ i, 2 ≤ (marked i).toNat + (marked (i+1)).toNat +
      (marked (i+2)).toNat + (marked (i+3)).toNat) :
    4 ≤ ∑ i, (marked i).toNat := by
  revert positive marked
  decide

end Burau4.OrbitTurnHeight
