import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.Degree

/-! The highest Laurent term gives a reflection obstruction for three turns. -/
namespace Burau4.ReflectionSupport

open LaurentPolynomial

variable {D : Type*} [CommRing D]
local notation "L" => LaurentPolynomial D

private abbrev exponent (i : ℤ) : WithBot ℤ := i

private theorem degree_eq (p : L) : p.degree = p.supDegree exponent :=
  Finset.max_eq_sup_withBot _

private theorem support_le_degree {p : L} {i : ℤ} (hi : i ∈ p.coeff.support) :
    (i : WithBot ℤ) ≤ p.degree := by
  rw [degree_eq]
  exact Finset.le_sup hi

private theorem degree_mul [IsDomain D] (p q : L) : (p*q).degree = p.degree+q.degree := by
  obtain rfl | hp := eq_or_ne p 0
  · simp
  obtain rfl | hq := eq_or_ne q 0
  · simp
  obtain ⟨a, ha, ea⟩ := AddMonoidAlgebra.exists_supDegree_mem_support exponent hp
  obtain ⟨b, hb, eb⟩ := AddMonoidAlgebra.exists_supDegree_mem_support exponent hq
  have pa : p.degree = (a : WithBot ℤ) := (degree_eq p).trans ea
  have qb : q.degree = (b : WithBot ℤ) := (degree_eq q).trans eb
  have ha' {i : ℤ} (h : i ∈ p.coeff.support) : i ≤ a :=
    WithBot.coe_le_coe.mp (pa ▸ support_le_degree h)
  have hb' {j : ℤ} (h : j ∈ q.coeff.support) : j ≤ b :=
    WithBot.coe_le_coe.mp (qb ▸ support_le_degree h)
  have hcoeff : (p*q).coeff (a+b) = p.coeff a * q.coeff b := by
    classical
    simp_rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b, ite_eq_left rfl]
    · intro j hj hne
      apply ite_eq_right
      intro e
      omega
    · exact fun h => (h hb).elim
    · intro i hi hne
      apply Finset.sum_eq_zero
      intro j hj
      apply ite_eq_right
      have hei := ha' hi
      have hej := hb' hj
      omega
    · exact fun h => (h ha).elim
  have htop : a+b ∈ (p*q).coeff.support := by
    rw [Finsupp.mem_support_iff, hcoeff]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
  apply le_antisymm
  · simp only [degree_eq]
    exact AddMonoidAlgebra.supDegree_mul_le (D := exponent) (fun _ _ => rfl)
  · rw [pa, qb, ← WithBot.coe_add]
    exact support_le_degree htop

private theorem degree_add_le (p q : L) : (p+q).degree ≤ max p.degree q.degree := by
  simp only [degree_eq]
  exact AddMonoidAlgebra.supDegree_add_le

private theorem degree_lt_add_ne_zero {p q : L} (h : p.degree < q.degree) :
    p+q ≠ 0 := by
  have he : (p+q).degree = q.degree := by
    simp only [degree_eq] at h ⊢
    exact AddMonoidAlgebra.supDegree_add_eq_right h
  intro hz
  have hh : q.degree = ⊥ := he.symm.trans (hz ▸ degree_zero)
  rw [hh] at h
  exact not_lt_bot h

private theorem exists_degree (p : L) (hp : p ≠ 0) :
    ∃ d : ℤ, p.degree = (d : WithBot ℤ) := by
  obtain ⟨d, _, hd⟩ := AddMonoidAlgebra.exists_supDegree_mem_support exponent hp
  exact ⟨d, (degree_eq _).trans hd⟩

private theorem bar_ne_zero {p : L} (hp : p ≠ 0) : invert p ≠ 0 :=
  fun e => hp (invert.injective (e.trans invert.map_zero.symm))

private theorem span_nonneg {p : L} (hp : p ≠ 0) {u v : ℤ}
    (hu : p.degree = (u : WithBot ℤ)) (hv : (invert p).degree = (v : WithBot ℤ)) :
    0 ≤ u+v := by
  obtain ⟨j, hj, he⟩ := AddMonoidAlgebra.exists_supDegree_mem_support exponent hp
  have hj' : -j ∈ (invert p).coeff.support := by
    rw [Finsupp.mem_support_iff, invert_apply, neg_neg]
    exact Finsupp.mem_support_iff.mp hj
  have hupper : ((-j : ℤ) : WithBot ℤ) ≤ (invert p).degree := by
    rw [degree_eq]
    exact Finset.le_sup hj'
  have e : j = u := WithBot.coe_injective (he.symm.trans ((degree_eq _).symm.trans hu))
  rw [hv, WithBot.coe_le_coe] at hupper
  omega

/-- When three Laurent polynomials have equal support centers, a positively
graded multiple of their mixed product dominates all three linear terms. -/
theorem balanced_sum_ne_zero [IsDomain D]
    {p q r s e f : L} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hs : (0 : WithBot ℤ) < s.degree) (he : e.degree = 0) (hf : f.degree = 0)
    (h₁ : invert p * q = p * invert q) (h₂ : invert p * r = p * invert r) :
    p + e*q + f*r + s*e*f*q*invert p*r ≠ 0 := by
  obtain ⟨P, hP⟩ := exists_degree p hp
  obtain ⟨Q, hQ⟩ := exists_degree q hq
  obtain ⟨R, hR⟩ := exists_degree r hr
  obtain ⟨P', hP'⟩ := exists_degree (invert p) (bar_ne_zero hp)
  obtain ⟨Q', hQ'⟩ := exists_degree (invert q) (bar_ne_zero hq)
  obtain ⟨R', hR'⟩ := exists_degree (invert r) (bar_ne_zero hr)
  have hsne : s ≠ 0 := by
    intro h
    simp [h] at hs
  obtain ⟨S, hS⟩ := exists_degree s hsne
  rw [hS, ← WithBot.coe_zero, WithBot.coe_lt_coe] at hs
  have hPQ : P' + Q = P + Q' := by
    have h := congrArg LaurentPolynomial.degree h₁
    simpa only [degree_mul, hP, hP', hQ, hQ', ← WithBot.coe_add, WithBot.coe_inj] using h
  have hPR : P' + R = P + R' := by
    have h := congrArg LaurentPolynomial.degree h₂
    simpa only [degree_mul, hP, hP', hR, hR', ← WithBot.coe_add, WithBot.coe_inj] using h
  have hnP := span_nonneg hp hP hP'
  have hnQ := span_nonneg hq hQ hQ'
  have hnR := span_nonneg hr hR hR'
  have d : (s*e*f*q*invert p*r).degree = ((S+Q+P'+R : ℤ) : WithBot ℤ) := by
    simp only [degree_mul, hS, hP', hQ, hR, he, hf, add_zero, WithBot.coe_add]
  have hmax : (p+e*q+f*r).degree ≤ max (max (P : WithBot ℤ) Q) R := by
    apply (degree_add_le _ _).trans
    rw [degree_mul f r, hf, hR, zero_add]
    have hbound := degree_add_le p (e*q)
    rw [degree_mul e q, he, hQ, zero_add, hP] at hbound
    exact max_le_max_right _ hbound
  apply degree_lt_add_ne_zero
  rw [d]
  apply hmax.trans_lt
  rw [max_lt_iff, max_lt_iff, WithBot.coe_lt_coe, WithBot.coe_lt_coe, WithBot.coe_lt_coe]
  omega

end Burau4.ReflectionSupport
