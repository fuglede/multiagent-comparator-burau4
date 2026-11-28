import Proofs.CubicCollection
import Proofs.CubicJet

/-! Quadratic and cubic coefficients of the collected weight-five products. -/
namespace Burau4.SecondJet

private def basisFiveCoord : Fin 6 → Multiplicative (ℤ × ℤ) :=
  ![Multiplicative.ofAdd (0,0), Multiplicative.ofAdd (-2,0),
    Multiplicative.ofAdd (1,0), Multiplicative.ofAdd (0,1),
    Multiplicative.ofAdd (0,-2), Multiplicative.ofAdd (0,0)]

private theorem jet_basisFive (i : Fin 6) :
    jet (basisFive i) = fifthTangent (basisFiveCoord i) := by
  fin_cases i
  · exact jet_wordFive_eq_fifthTangent false false false
  · exact jet_wordFive_eq_fifthTangent false false true
  · exact jet_wordFive_eq_fifthTangent false true false
  · exact jet_wordFive_eq_fifthTangent false true true
  · exact jet_wordFive_eq_fifthTangent true true false
  · exact jet_wordFive_eq_fifthTangent true true true

private theorem jet_wordFiveProduct (m : Fin 6 → ℤ) :
    jet (wordFiveProduct m) = fifthTangent
      (Multiplicative.ofAdd (m 2 - 2*m 1, m 3 - 2*m 4)) := by
  calc
    jet (wordFiveProduct m) =
        (List.ofFn fun i => jet (basisFive i ^ m i)).prod := by
      rw [wordFiveProduct, map_list_prod, List.map_ofFn]
      rfl
    _ = fifthTangent (List.ofFn fun i => basisFiveCoord i ^ m i).prod := by
      rw [map_list_prod, List.map_ofFn]
      change (List.ofFn fun i => jet (basisFive i ^ m i)).prod =
        (List.ofFn fun i => fifthTangent (basisFiveCoord i ^ m i)).prod
      simp only [map_zpow, jet_basisFive]
    _ = fifthTangent (Multiplicative.ofAdd (m 2 - 2*m 1, m 3 - 2*m 4)) := by
      congr 1
      apply Multiplicative.toAdd.injective
      simp [List.ofFn_succ, basisFiveCoord, sub_eq_add_neg, mul_comm]
      <;> omega

/-- The collected weight-five product passes the quadratic test exactly
when the two mixed exponents satisfy the indicated relations. -/
theorem quadratic_product_eq_one_iff (m : Fin 6 → ℤ) :
    jet (wordFiveProduct m) = 1 ↔ m 2 = 2*m 1 ∧ m 3 = 2*m 4 := by
  rw [jet_wordFiveProduct, ← fifthTangent.map_one, fifthTangent_injective.eq_iff]
  change (m 2 - 2*m 1, m 3 - 2*m 4) = (0,0) ↔ _
  simp only [Prod.mk.injEq, sub_eq_zero]

end Burau4.SecondJet

namespace Burau4.CubicJet

/-- Multiply the four quadratic-blind generators in their fixed order. -/
def blindProduct (k : Fin 4 → ℤ) : FirstJet.F := (List.ofFn fun i => blindWord i ^ k i).prod

theorem jet_blindProduct (k : Fin 4 → ℤ) :
    jet (blindProduct k) =
      tangent (coord (k 0+36*k 1) (-9*k 1+27*k 2) (-27*k 1+81*k 2+k 3)) := by
  calc
    jet (blindProduct k) = (List.ofFn fun i => jet (blindWord i ^ k i)).prod := by
      rw [blindProduct, map_list_prod, List.map_ofFn]
      rfl
    _ = tangent (List.ofFn fun i => blindCoord i ^ k i).prod := by
      rw [map_list_prod, List.map_ofFn]
      change (List.ofFn fun i => jet (blindWord i ^ k i)).prod =
        (List.ofFn fun i => tangent (blindCoord i ^ k i)).prod
      simp only [map_zpow, blindWord_image]
    _ = tangent (coord (k 0+36*k 1) (-9*k 1+27*k 2) (-27*k 1+81*k 2+k 3)) := by
      congr 1
      apply Multiplicative.toAdd.injective
      simp [List.ofFn_succ, blindCoord, coord, mul_comm]
      <;> omega

end Burau4.CubicJet
