import Proofs.TurnDegrees

/-! The two highest Laurent coefficients. The last parameter in a pair
is the ratio of the second coefficient to the first. -/
namespace Burau4.TurnDegrees
open LaurentPolynomial

structure Top (f : R) (n a k : ℤ) : Prop where
  above : ∀ i, n < i → f.coeff i = 0
  first : f.coeff n = a
  second : f.coeff (n-1) = a*k
  nz : a ≠ 0

variable {f g : R} {n a k m b l : ℤ}

theorem coeff_mul_top (x : ∀ i, n < i → f.coeff i = 0) (y : ∀ i, m < i → g.coeff i = 0)
    (i : ℤ) (hi : n+m-1 ≤ i) :
    (f*g).coeff i = f.coeff n * g.coeff (i-n) + f.coeff (n-1) * g.coeff (i-(n-1)) := by
  classical
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  let p := fun j : ℤ => f.coeff j * g.coeff (-j+i)
  have he : ∑ j ∈ f.coeff.support, p j = ∑ j ∈ ({n,n-1} : Finset ℤ), p j := by
    let t : Finset ℤ := {n,n-1}
    trans ∑ j ∈ f.coeff.support ∪ t, p j
    · apply Finset.sum_subset Finset.subset_union_left
      intro j hj hj'
      simp [p,Finsupp.notMem_support_iff.mp hj']
    · symm
      apply Finset.sum_subset Finset.subset_union_right
      intro j _ hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      by_cases e : n < j
      · simp [p,x j e]
      · simp [p,y (-j+i) (by omega)]
  rw [he]
  simp [p,sub_eq_neg_add]

theorem Top.mul (x : Top f n a k) (y : Top g m b l) :
    Top (f*g) (n+m) (a*b) (k+l) := by
  constructor
  · intro i hi
    rw [coeff_mul_top x.above y.above i (by omega),y.above _ (by omega),y.above _ (by omega)]
    ring
  · rw [coeff_mul_top x.above y.above _ (by omega),show n+m-n=m by omega,y.above (n+m-(n-1)) (by omega),
      x.first,y.first]
    ring
  · rw [coeff_mul_top x.above y.above _ (by omega),show n+m-1-n=m-1 by omega,show n+m-1-(n-1)=m by omega,
      x.first,x.second,y.first,y.second]
    ring
  · exact mul_ne_zero x.nz y.nz

theorem Top.neg (x : Top f n a k) : Top (-f) n (-a) k := by
  constructor
  · intro i h; simp [x.above i h]
  · simp [x.first]
  · simp [x.second]
  · exact neg_ne_zero.mpr x.nz

theorem top_T (n : ℤ) : Top (T n) n 1 0 := by
  constructor
  · intro i hi; simp [T,-single_eq_C_mul_T,AddMonoidAlgebra.coeff_single,ne_of_lt hi]
  · simp [T,-single_eq_C_mul_T]
  · simp [T,-single_eq_C_mul_T,AddMonoidAlgebra.coeff_single]
  · decide

/-- At adjacent degrees the smaller summand changes the second
coefficient by its leading coefficient. -/
theorem Top.add_lower (x : Top f n a k) (y : Top g m b l)
    (h : m < n) (r : ℤ) (hr : b = a*r) :
    Top (f+g) n a (k + if n=m+1 then r else 0) := by
  constructor
  · intro i hi
    simp [x.above i hi,y.above i (by omega)]
  · simp [x.first,y.above n h]
  · by_cases e : n=m+1
    · simp [y.first,hr,e,mul_add]; simpa [e] using x.second
    · simp [x.second,y.above (n-1) (by omega),e]
  · exact x.nz

/-- If the two ratios differ, adding g cannot erase both outer coefficients
of f while the two other terms are strictly below them. -/
private theorem two_survive {p q : R} {d e c i j u : ℤ}
    (x : Top f n a k) (y : Top g m b l) (z : Top p d c i) (w : Top q e j u)
    (h : f+g+p = q) (hk : k ≠ l) (he : e < n-1) : n-1 ≤ d := by
  by_contra! hd
  have hc (v : ℤ) (hv : n-1 ≤ v) : f.coeff v + g.coeff v = 0 := by
    have := congrArg (fun r : R => r.coeff v) h
    simpa [z.above v (by omega),w.above v (by omega)] using this
  rcases lt_trichotomy n m with hm|rfl|hm
  · have := hc m (by omega)
    rw [x.above m hm,y.first,zero_add] at this
    exact y.nz this
  · have h₀ := hc n (by omega)
    have h₁ := hc (n-1) le_rfl
    rw [x.first,y.first] at h₀
    rw [x.second,y.second] at h₁
    apply mul_ne_zero x.nz (sub_ne_zero.mpr hk)
    linear_combination h₁ - l*h₀
  · have := hc n (by omega)
    rw [y.above n hm,x.first,add_zero] at this
    exact x.nz this

/-- All four terms of the five-turn versus three-turn comparison.
If the full path beats the opposite side by more than one, both shorter
paths must be close, and at least one must reach the full degree. -/
theorem four_terms {p q : R} {d e c i j u : ℤ}
    (x : Top f n a k) (y : Top g m b l) (z : Top p d c i) (w : Top q e j u)
    (h : f+g+p = q) (hl : k ≠ l) (hi : k ≠ i) (he : e < n-1) :
    n-1 ≤ m ∧ n-1 ≤ d ∧ (n ≤ m ∨ n ≤ d) := by
  refine ⟨two_survive x z y w (by rw [add_right_comm,h]) hi he,
    two_survive x y z w h hl he,?_⟩
  by_contra! hm
  have := congrArg (fun r : R => r.coeff n) h
  exact x.nz (by simpa [x.first,y.above n hm.1,z.above n hm.2,w.above n (by omega)] using this)

end Burau4.TurnDegrees
