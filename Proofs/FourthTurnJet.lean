import Statement
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.LinearCombination

/-! The first-order rank-one obstruction at the positive specialization. -/
namespace Burau4.FourthTurnJet

open LaurentPolynomial Matrix

noncomputable section

abbrev D := DualNumber ℤ

private def dual (a b : ℤ) : D := (a,b)

@[simp] private theorem dual_fst (a b : ℤ) : (dual a b).fst = a := rfl
@[simp] private theorem dual_snd (a b : ℤ) : (dual a b).snd = b := rfl
@[simp] private theorem dual_mul (a b c d : ℤ) :
    dual a b * dual c d = dual (a*c) (a*d+b*c) := rfl

private def tangent (k : ℤ) : Dˣ :=
  ⟨dual 1 k, dual 1 (-k), by apply TrivSqZeroExt.ext <;> simp,
    by apply TrivSqZeroExt.ext <;> simp⟩

private def tangentHom : Multiplicative ℤ →* Dˣ where
  toFun k := tangent k.toAdd
  map_one' := Units.ext rfl
  map_mul' a b := Units.ext (by apply TrivSqZeroExt.ext <;> simp [tangent, add_comm])

private theorem tangent_pow (k : ℤ) : ((tangent 1)^k).val = dual 1 k := by
  have h := map_zpow tangentHom (Multiplicative.ofAdd (1 : ℤ)) k
  have e := congrArg Units.val h.symm
  simpa [tangentHom, tangent] using e

/-- Laurent evaluation at one to first order. -/
def positiveJet : R →+* D :=
  LaurentPolynomial.eval₂ (Int.castRingHom D) (tangent 1)

/-- The signed Laurent character ( (-t)^k ). -/
def character (k : ℤ) : R := C (((-1 : ℤˣ)^k).val) * T k

@[simp] theorem character_zero : character 0 = 1 := by simp [character]

private theorem character_jet_eq_one {k : ℤ} (h : positiveJet (character k) = 1) :
    k = 0 := by
  let a := (((-1 : ℤˣ)^k).val)
  have e : positiveJet (character k) = ((a : D) * dual 1 k) := by
    simp only [positiveJet, character, map_mul, eval₂_C, eval₂_T, tangent_pow]
    rfl
  rw [e] at h
  have hf := congrArg TrivSqZeroExt.fst h
  have hs := congrArg TrivSqZeroExt.snd h
  have ha : a = 1 := by simpa [a] using hf
  have hk : a*k = 0 := by simpa [DualNumber.snd_mul, a] using hs
  simpa [ha] using hk

private theorem dual_mul_cancel_right {x y : D} (hy : y.fst ≠ 0) (h : x*y = 0) : x = 0 := by
  have hx : x.fst = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hy
    exact congrArg TrivSqZeroExt.fst h
  have hx' : x.snd = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hy
    simpa [DualNumber.snd_mul, hx] using congrArg TrivSqZeroExt.snd h
  exact TrivSqZeroExt.ext hx hx'

private theorem dual_mul_eq_zero {x y : D} (hx : x.fst = 0) (hy : y.fst = 0) : x*y = 0 :=
  TrivSqZeroExt.ext (by simp [hx]) (by simp [hx, hy])

/-- Vanishing of all two-by-two minors, in the form used for ( I-G ). -/
def HasRankAtMostOne (M : Burau4.M) : Prop :=
  ∀ i j k l, M i j * M k l = M i l * M k j

/-- A rank-one matrix specializing to zero away from its third diagonal
entry has zero first jet in its first diagonal entry. -/
theorem first_diagonal_jet_zero {M : Burau4.M} (hM : HasRankAtMostOne M)
    (h02 : (positiveJet (M 0 2)).fst = 0) (h20 : (positiveJet (M 2 0)).fst = 0)
    (h22 : (positiveJet (M 2 2)).fst ≠ 0) : positiveJet (M 0 0) = 0 := by
  apply dual_mul_cancel_right h22
  rw [← map_mul, hM 0 0 2 2, map_mul]
  exact dual_mul_eq_zero h02 h20

/-- The rank-one first jet kills a signed monomial character in the first
coordinate. A nonzero entry in the first row then kills the whole vector. -/
theorem character_zero_and_vector_fixed
    {M : Burau4.M} (hM : HasRankAtMostOne M) (h01 : M 0 1 ≠ 0)
    (h02 : (positiveJet (M 0 2)).fst = 0) (h20 : (positiveJet (M 2 0)).fst = 0)
    (h22 : (positiveJet (M 2 2)).fst ≠ 0)
    {p q : R} (hp : (positiveJet p).fst ≠ 0) (hq : (positiveJet q).fst = 0)
    {k : ℤ} (h : M 0 0*p + M 0 2*q = (1-character k)*p) :
    k = 0 ∧ M *ᵥ ![p,0,q] = 0 := by
  have hjet := congrArg positiveJet h
  simp only [map_add, map_sub, map_mul, map_one, first_diagonal_jet_zero hM h02 h20 h22,
    zero_mul, zero_add, dual_mul_eq_zero h02 hq] at hjet
  have hk : k = 0 := character_jet_eq_one
    (sub_eq_zero.mp (dual_mul_cancel_right hp hjet.symm)).symm
  refine ⟨hk, ?_⟩
  have he : M 0 0*p + M 0 2*q = 0 := by simpa [hk] using h
  funext i
  change (M *ᵥ ![p,0,q]) i = 0
  have heval : (M *ᵥ ![p,0,q]) i = M i 0*p + M i 2*q := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [heval]
  apply (mul_right_cancel₀ h01)
  rw [zero_mul]
  linear_combination M i 1 * he - p * (hM 0 0 i 1) - q * (hM 0 2 i 1)

end
end Burau4.FourthTurnJet
