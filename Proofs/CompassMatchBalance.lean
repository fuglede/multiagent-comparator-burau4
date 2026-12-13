import Proofs.CompassMatchInterpolate

/-! Degree and sign obstructions to matching the two projected norms. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

open LaurentPolynomial

theorem Good.ne {x : R} (h : Good x) : x ≠ 0 := by
  intro he
  have := h.p
  simp [he] at this

theorem Good.degree {x : R} (h : Good x) : ∃ n : ℤ, x.degree = (n : WithBot ℤ) := by
  obtain ⟨n,_,hn⟩ := AddMonoidAlgebra.exists_supDegree_mem_support
    (fun i : ℤ => (i : WithBot ℤ)) h.ne
  exact ⟨n,(ReflectionSupport.degree_eq _).trans hn⟩

theorem deg_add_low {x y : R} (h : y.degree < x.degree) : (x+y).degree = x.degree := by
  simp only [ReflectionSupport.degree_eq] at h ⊢
  exact AddMonoidAlgebra.supDegree_add_eq_left h

theorem neg_delta : (-delta).degree = ((2 : ℤ) : WithBot ℤ) := by
  rw [← delta_deg]
  simp only [ReflectionSupport.degree_eq,AddMonoidAlgebra.supDegree_neg]

variable {x y p q : R}

theorem large_first (hx : Good x) (hp : Good p) (hq : Good q)
    (hn : p ≠ delta) (h : x*p = delta*(x+y-delta)) (g : y*q = x*p)
    (ht : ((2 : ℤ) : WithBot ℤ) < x.degree) (hle : y.degree ≤ x.degree) : False := by
  have hu : (x+y-delta).degree ≤ x.degree := by
    rw [sub_eq_add_neg]
    exact (ReflectionSupport.degree_add_le _ _).trans
      (max_le ((ReflectionSupport.degree_add_le _ _).trans (max_le le_rfl hle))
        (neg_delta.le.trans ht.le))
  have hd := congrArg LaurentPolynomial.degree h
  rw [ReflectionSupport.degree_mul,ReflectionSupport.degree_mul,delta_deg] at hd
  have hs : p = 1 := by
    apply hp.short hn
    obtain ⟨i,hi⟩ := hx.degree
    obtain ⟨j,hj⟩ := hp.degree
    have hh := hd.le.trans (add_le_add_right hu _)
    rw [hi,hj,← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_le_coe] at hh
    rw [hj,WithBot.coe_le_coe]; omega
  rw [hs,mul_one] at h g
  have hh : y.degree < x.degree := by
    by_contra! hge
    have he := hle.antisymm hge
    obtain ⟨i,hi⟩ := hx.degree
    obtain ⟨j,hj⟩ := hq.degree
    have hz := congrArg LaurentPolynomial.degree g
    rw [ReflectionSupport.degree_mul,he,hi,hj,← WithBot.coe_add,WithBot.coe_inj] at hz
    have hq' := hq.short (by intro hv; rw [hv,delta_deg,WithBot.coe_inj] at hj; omega)
      (by rw [hj,WithBot.coe_le_coe]; omega)
    rw [hq',mul_one] at g
    have hm := congrArg minus h
    rw [g,map_mul,map_sub,map_add,delta_minus] at hm
    omega
  have hv : (x+y-delta).degree = x.degree := by
    rw [sub_eq_add_neg,deg_add_low (x := x+y) (by rw [neg_delta,deg_add_low hh]; exact ht),
      deg_add_low hh]
  have hi := congrArg LaurentPolynomial.degree h
  obtain ⟨i,he⟩ := hx.degree
  rw [ReflectionSupport.degree_mul,hv,delta_deg,he,← WithBot.coe_add,WithBot.coe_inj] at hi
  omega


theorem balance (hx : Good x) (hy : Good y) (hp : Good p) (hq : Good q)
    (h : x*p = delta*(x+y-delta)) (g : y*q = delta*(x+y-delta)) :
    x = delta ∨ y = delta := by
  by_contra! hn
  have ha : p ≠ delta := by
    intro he
    rw [he,mul_comm x,mul_right_inj' delta_good.ne] at h
    apply hn.2
    linear_combination -h
  have hb : q ≠ delta := by
    intro he
    rw [he,mul_comm y,mul_right_inj' delta_good.ne] at g
    apply hn.1
    linear_combination -g
  by_cases ht : max x.degree y.degree ≤ ((2 : ℤ) : WithBot ℤ)
  · obtain ⟨hl,hr⟩ := max_le_iff.mp ht
    have hm := congrArg minus h
    rw [hx.short hn.1 hl,hy.short hn.2 hr,map_mul,map_mul,map_sub,map_add,map_one,
      delta_minus] at hm
    have := hp.m
    omega
  · rcases le_total y.degree x.degree with hl|hr
    · rw [max_eq_left hl] at ht
      exact large_first hx hp hq ha h (g.trans h.symm) (lt_of_not_ge ht) hl
    · rw [max_eq_right hr] at ht
      rw [add_comm x y] at g
      rw [add_comm x y] at h
      exact large_first hy hq hp hb g (h.trans g.symm) (lt_of_not_ge ht) hr
end
end Burau4.Compass.Match
