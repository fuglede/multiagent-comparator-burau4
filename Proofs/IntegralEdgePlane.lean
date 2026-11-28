import Proofs.SingleEntry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rigidity of the integral Laurent norm on the plane of a Burau edge. -/
namespace Burau4.EdgePlane

open LaurentPolynomial
open scoped BigOperators

/-- The constant coefficient of the Laurent norm is the integral coefficient
sum of squares. -/
theorem norm_constant (x : R) :
    (x * invert x).coeff 0 = ∑ i ∈ x.coeff.support, x.coeff i ^ 2 := by
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_congr rfl ?_
  intro i hi
  change (∑ j ∈ (invert x).coeff.support,
    if i + j = 0 then x.coeff i * (invert x).coeff j else 0) = _
  rw [Finset.sum_eq_single (-i)]
  · simp [pow_two]
  · intro j _ hj
    have h : i + j ≠ 0 := by omega
    simp [h]
  · intro hn
    exact (hn (Finsupp.mem_support_iff.mpr (by
      simpa using (Finsupp.mem_support_iff.mp hi)))).elim

private theorem support_card_le_norm (x : R) :
    (x.coeff.support.card : ℤ) ≤ ∑ i ∈ x.coeff.support, x.coeff i ^ 2 := by
  calc
    _ = ∑ _ ∈ x.coeff.support, (1 : ℤ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have hn : x.coeff i ≠ 0 := Finsupp.mem_support_iff.mp hi
      rcases lt_or_gt_of_ne hn with hm | hm
      · have hle : x.coeff i ≤ -1 := by omega
        nlinarith
      · have hge : 1 ≤ x.coeff i := by omega
        nlinarith

private theorem eq_signed_monomial (x : R) (h : x * invert x = 1)
    (hc : x.coeff.support.card = 1) : ∃ k : ℤ, x = T k ∨ x = -T k := by
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
  have hconst := norm_constant x
  rw [h, hk, Finset.sum_singleton] at hconst
  have hs : (x.coeff k - 1) * (x.coeff k + 1) = 0 := by
    have he : 1 = x.coeff k ^ 2 := by simpa using hconst
    nlinarith
  have hsingle : x = AddMonoidAlgebra.single k (x.coeff k) := by
    apply LaurentPolynomial.ext
    intro i
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hi : i = k
    · simp [hi]
    · have hzero : x.coeff i = 0 := Finsupp.notMem_support_iff.mp (by simp [hk, hi])
      simp [hzero, Ne.symm hi]
  refine ⟨k, ?_⟩
  rcases mul_eq_zero.mp hs with hp | hn
  · have he : x.coeff k = 1 := by omega
    left
    rw [hsingle, he, LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul]
  · have he : x.coeff k = -1 := by omega
    right
    rw [hsingle, he, LaurentPolynomial.single_eq_C_mul_T, map_neg, map_one, neg_one_mul]

/-- An integral Laurent vector of unit norm in the two equal-norm axes has
one zero coordinate and a signed unit monomial in the other. -/
theorem unit_two_axis (x z : R) (h : x * invert x + z * invert z = 1) :
    (z = 0 ∧ ∃ k : ℤ, x = T k ∨ x = -T k) ∨
    (x = 0 ∧ ∃ k : ℤ, z = T k ∨ z = -T k) := by
  have ht := congrArg (fun p : R => p.coeff 0) h
  have ht' : (∑ i ∈ x.coeff.support, x.coeff i ^ 2) +
      (∑ i ∈ z.coeff.support, z.coeff i ^ 2) = 1 := by
    simpa [AddMonoidAlgebra.coeff_add, norm_constant] using ht
  have hcx := support_card_le_norm x
  have hcz := support_card_le_norm z
  have hc : x.coeff.support.card + z.coeff.support.card ≤ 1 := by omega
  by_cases hx : x = 0
  · right
    have hzn : z * invert z = 1 := by simpa [hx] using h
    have h0 : z ≠ 0 := by
      intro he
      simp [he] at hzn
    have hpos : 0 < z.coeff.support.card := Finset.card_pos.mpr
      (Finsupp.support_nonempty_iff.mpr (fun e => h0 (by ext i; simp [e])))
    exact ⟨hx, eq_signed_monomial z hzn (by omega)⟩
  · left
    have hpos : 0 < x.coeff.support.card := Finset.card_pos.mpr
      (Finsupp.support_nonempty_iff.mpr (fun e => hx (by ext i; simp [e])))
    have hz0 : z.coeff.support.card = 0 := by omega
    have hz : z = 0 := AddMonoidAlgebra.coeff_eq_zero.mp
      (Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp hz0))
    have hnorm : x * invert x = 1 := by simpa [hz] using h
    exact ⟨hz, eq_signed_monomial x hnorm (by omega)⟩

/-- The orbit of the first axis meets the outer coordinate plane only in its
first and third coordinate lines. The nonzero coordinate is a signed Laurent
monomial. -/
theorem first_column_on_axis (w : Braid) (hm : (rho w).val 1 0 = 0) :
    ((rho w).val 2 0 = 0 ∧ ∃ k : ℤ,
      (rho w).val 0 0 = T k ∨ (rho w).val 0 0 = -T k) ∨
    ((rho w).val 0 0 = 0 ∧ ∃ k : ℤ,
      (rho w).val 2 0 = T k ∨ (rho w).val 2 0 = -T k) :=
  unit_two_axis _ _ (SingleEntry.first_column_norm_on_edge_plane w hm)

end Burau4.EdgePlane
