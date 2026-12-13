import Proofs.CompassCuspCriteria

/-! Separated coefficient intervals for polynomial matrices. Two occupied intervals on one side force two different matches on the other. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

def cap (k : ℕ) (A : PM) := ∀ i j, (A i j).natDegree ≤ k

def zone (lo hi : ℕ) (A : PM) := ∀ i j t, (A i j).coeff t ≠ 0 → lo ≤ t ∧ t ≤ hi

def lift (t : ℕ) (A : PM) := (X^t : ℤ[X]) • A

variable {A B C D : PM} {n m k l u v w z : ℕ}

theorem lift_add (n m : ℕ) (A : PM) : lift (n+m) A = lift n (lift m A) := by
  rw [lift,lift,lift,pow_add,mul_smul]

theorem lift_zero (n : ℕ) : lift n 0 = 0 := smul_zero _

theorem lift_ne (n : ℕ) (h : A ≠ 0) : lift n A ≠ 0 :=
  smul_ne_zero (pow_ne_zero _ X_ne_zero) h

theorem cap.shift (h : cap k A) (n : ℕ) : zone n (n+k) (lift n A) := by
  intro i j t ht
  rw [lift,Matrix.smul_apply,smul_eq_mul,coeff_X_pow_mul'] at ht
  split at ht
  · have hh := le_of_not_gt fun hl => ht (coeff_eq_zero_of_natDegree_lt ((h i j).trans_lt hl))
    omega
  · contradiction

theorem coeff_ext (h : ∀ i j t, (A i j).coeff t = (B i j).coeff t) : A = B :=
  Matrix.ext fun i j => AddMonoidAlgebra.ext (Finsupp.ext (h i j))

theorem occupied (h : A ≠ 0) : ∃ i j t, (A i j).coeff t ≠ 0 := by
  by_contra! hh
  exact h (coeff_ext fun i j t => by simp [hh])

theorem zone.hit (ha : zone n m A) (hb : zone k l B) (hc : zone u v C) (hd : zone w z D)
    (he : A+B=C+D) (hn : A ≠ 0) (hs : m < k ∨ l < n) :
    (n ≤ v ∧ u ≤ m) ∨ (n ≤ z ∧ w ≤ m) := by
  obtain ⟨i,j,t,ht⟩ := occupied hn
  have := ha i j t ht
  have hz : (B i j).coeff t = 0 := by
    by_contra hu
    have := hb i j t hu
    omega
  have hh := congrArg (fun Z : PM => (Z i j).coeff t) he
  simp only [Matrix.add_apply,coeff_add,hz,add_zero] at hh
  by_cases hh' : (C i j).coeff t = 0
  · rw [hh',zero_add] at hh
    have := hd i j t (hh ▸ ht)
    omega
  · have := hc i j t hh'
    omega


theorem zone.split (ha : zone n m A) (hb : zone k l B) (hc : zone u v C) (hd : zone w z D)
    (he : A+B=C+D) (hs : max m v < min k w) : A=C ∧ B=D := by
  have hh : A=C := by
    refine coeff_ext fun i j t => ?_
    have ht := congrArg (fun Z : PM => (Z i j).coeff t) he
    simp only [Matrix.add_apply,coeff_add] at ht
    by_cases h : t ≤ max m v
    · have h₁ : (B i j).coeff t = 0 := by
        by_contra hn
        have := hb i j t hn
        omega
      have h₂ : (D i j).coeff t = 0 := by
        by_contra hn
        have := hd i j t hn
        omega
      simpa [h₁,h₂] using ht
    · have h₁ : (A i j).coeff t = 0 := by
        by_contra hn
        have := ha i j t hn
        omega
      have h₂ : (C i j).coeff t = 0 := by
        by_contra hn
        have := hc i j t hn
        omega
      rw [h₁,h₂]
  exact ⟨hh,add_left_cancel (hh ▸ he : C+B=C+D)⟩

theorem zone.matching {a c r s : ℕ}
    (ha : zone n (n+r) A) (hb : zone (n+c) (n+c+r) B)
    (hc : zone m (m+s) C) (hd : zone (m+a) (m+a+s) D)
    (he : A+B=C+D) (h₁ : A ≠ 0) (h₂ : B ≠ 0)
    (la : r+s < a) (lc : r+s < c) :
    A=C ∧ B=D ∧ n ≤ m+s ∧ m ≤ n+r ∧ n+c ≤ m+a+s ∧ m+a ≤ n+c+r := by
  have hx := ha.hit hb hc hd he h₁ (by omega)
  have hy := hb.hit ha hc hd ((add_comm B A).trans he) h₂ (by omega)
  obtain ⟨h,h'⟩ := ha.split hb hc hd he (by omega)
  exact ⟨h,h',by omega⟩
end
end Burau4.Compass.Match
