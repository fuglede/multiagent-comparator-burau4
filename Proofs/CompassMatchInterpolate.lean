import Proofs.CompassMatchScalar

/-! A symmetric Laurent polynomial of radius at most two is determined by the values at the two signs and a fourth root. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

open LaurentPolynomial ReflectionSupport

def small (a b c : ℤ) : R :=
  LaurentPolynomial.C a +
    (LaurentPolynomial.C b * T 1 + LaurentPolynomial.C b * T (-1)) +
    (LaurentPolynomial.C c * T 2 + LaurentPolynomial.C c * T (-2))

theorem support_bound {x : R} (h : x.degree ≤ ((2 : ℤ) : WithBot ℤ))
    {n : ℤ} (hn : 2 < n) : x.coeff n = 0 := by
  by_contra ht
  have he : (n : WithBot ℤ) ≤ x.degree := by
    rw [degree_eq]
    exact Finset.le_sup (Finsupp.mem_support_iff.mpr ht)
  exact hn.not_ge (WithBot.coe_le_coe.mp (he.trans h))

theorem small_eq {x : R} (hs : invert x = x) (h : x.degree ≤ ((2 : ℤ) : WithBot ℤ)) :
    x = small (x.coeff 0) (x.coeff 1) (x.coeff 2) := by
  have he (n : ℤ) : x.coeff (-n) = x.coeff n := by rw [← invert_apply,hs]
  apply LaurentPolynomial.ext
  intro i
  have ht (a n : ℤ) : (LaurentPolynomial.C a * T n).coeff i = if n = i then a else 0 := by
    rw [← single_eq_C_mul_T]; exact Finsupp.single_apply
  simp only [small,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,C_apply,ht]
  by_cases hk : -2 ≤ i ∧ i ≤ 2
  · obtain rfl|rfl|rfl|rfl|rfl : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals norm_num [he]
  have hi : x.coeff i = 0 := by
    rcases lt_or_ge i (-2) with hi|hi
    · rw [← he]; exact support_bound h (by omega)
    · exact support_bound h (by omega)
  rw [hi]
  split_ifs <;> omega


theorem small_values (a b c : ℤ) :
    plus (small a b c) = a-2*b+2*c ∧ minus (small a b c) = a+2*b+2*c ∧
    (fourth (small a b c)).re = a-2*c := by
  have h₁ : fourth (T 1) = ii := by rw [fourth,LaurentPolynomial.eval₂_T]; decide +kernel
  have h₂ : fourth (T (-1)) = -ii := by rw [fourth,LaurentPolynomial.eval₂_T]; decide +kernel
  have h₃ : fourth (T 2) = -1 := by rw [fourth,LaurentPolynomial.eval₂_T]; decide +kernel
  have h₄ : fourth (T (-2)) = -1 := by rw [fourth,LaurentPolynomial.eval₂_T]; decide +kernel
  refine ⟨?_,?_,?_⟩
  · simp [small,plus,LaurentPolynomial.eval₂_T]; ring
  · simp [small,minus,LaurentPolynomial.eval₂_T]; ring
  · simp [small,h₁,h₂,h₃,h₄]; ring

theorem delta_deg : delta.degree = ((2 : ℤ) : WithBot ℤ) := by
  have hp : u.degree = ((-1 : ℤ) : WithBot ℤ) := (TurnDegrees.ends_T (-1)).neg.hi
  have hq : z.degree = ((1 : ℤ) : WithBot ℤ) := (TurnDegrees.ends_T 1).neg.hi
  have he := TurnDegrees.deg_add (TurnDegrees.deg_add hp hq (by decide))
    TurnDegrees.ends_one.neg.hi (by decide)
  rw [delta_eq,pow_two,sub_eq_add_neg,ReflectionSupport.degree_mul,he,← WithBot.coe_add]
  rfl

theorem delta_minus : minus delta = 9 := by
  rw [delta_eq,map_pow,map_sub,map_add,map_one,value_u.2.1,value_z.2.1]
  decide

theorem interpolate {x y : R} (hx : Good x) (hy : Good y)
    (dx : x.degree ≤ ((2 : ℤ) : WithBot ℤ)) (dy : y.degree ≤ ((2 : ℤ) : WithBot ℤ))
    (hm : minus x = minus y) : x = y := by
  have he (f : R) :=
    small_values (f.coeff 0) (f.coeff 1) (f.coeff 2)
  have ex := he x
  have ey := he y
  rw [← small_eq hx.symm dx,hx.p,hx.i,show (1 : G).re = 1 from rfl,hm] at ex
  rw [← small_eq hy.symm dy,hy.p,hy.i,show (1 : G).re = 1 from rfl] at ey
  rw [small_eq hx.symm dx,small_eq hy.symm dy]
  congr 1 <;> omega

theorem Good.short {x : R} (hx : Good x) (hn : x ≠ delta)
    (hd : x.degree ≤ ((2 : ℤ) : WithBot ℤ)) : x = 1 := by
  rcases hx.m with h|h
  · exact interpolate hx (y := 1) ⟨map_one _,map_one _,Or.inl (map_one _),map_one _⟩ hd
      (by rw [TurnDegrees.ends_one.hi]; decide) (h.trans (map_one _).symm)
  · exact (hn (interpolate hx delta_good hd delta_deg.le (h.trans delta_minus.symm))).elim
end
end Burau4.Compass.Match
