import Proofs.CompassRayTrace

/-! The two residues where the degree could wrap around the
period both leave a term of degree s-1. Thus a trace shorter than
s-3 must be an actual monomial. -/
namespace Burau4.Compass.Ray
open Polynomial
noncomputable section

variable {s n : ℕ} {f p : ℤ[X]}

theorem unique_short (hp : p.natDegree < s) (hf : f.natDegree < s)
    (he : X^s-1 ∣ p-f) : p = f := by
  by_contra hn
  have hh := natDegree_le_of_dvd he (sub_ne_zero.mpr hn)
  have he' : (X^s-1 : ℤ[X]).natDegree = s := by simpa using
    (natDegree_X_pow_sub_C (n := s) (1 : ℤ))
  exact (not_lt_of_ge (he' ▸ hh)) ((natDegree_sub_le p f).trans_lt (max_lt hp hf))

theorem disc_degree : disc.natDegree ≤ 2 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (by simp)) (by simp))

theorem wrap_term (hn : 1 < n) (hf : f.natDegree < s)
    (hd : X^s-1 ∣ disc*X^n - f) :
    (s = n+1 → eval 0 f = -1 ∧ f.natDegree = n) ∧ (s = n+2 → eval 0 f = 1 ∧ f.natDegree = n+1) := by
  have hp : n ≠ 0 := by omega
  constructor
  · intro hs; subst s
    have he : (X^n-1+X : ℤ[X]) - f =
        (disc*X^n - f) - (X^(n+1)-1)*(X-1) := by
      rw [disc,pow_succ]; ring
    have ht : (X^n-1+X : ℤ[X]).natDegree < n+1 := by
      apply (natDegree_add_le _ _).trans_lt
      exact max_lt ((natDegree_sub_le _ _).trans_lt (by simp)) (by simp; omega)
    rw [← unique_short ht hf (by rw [he]; exact dvd_sub hd (dvd_mul_right _ _))]
    refine ⟨by simp [hp],?_⟩
    have hh : (X^n-1 : ℤ[X]).natDegree = n := by
      simpa using (natDegree_X_pow_sub_C (n := n) (1 : ℤ))
    rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X,hh]),hh]
  · intro hs; subst s
    have he : (X^n-X^(n+1)+1 : ℤ[X]) - f =
        (disc*X^n - f) - (X^(n+2)-1) := by rw [disc,pow_add,pow_succ]; ring
    have ht : (X^n-X^(n+1)+1 : ℤ[X]).natDegree < n+2 := by
      apply (natDegree_add_le _ _).trans_lt
      exact max_lt ((natDegree_sub_le _ _).trans_lt (by simp)) (by simp)
    rw [← unique_short ht hf (by rw [he]; exact dvd_sub hd (dvd_refl _))]
    refine ⟨by simp [hp],?_⟩
    have hh : (X^n-X^(n+1) : ℤ[X]).natDegree = n+1 := by
      rw [natDegree_sub_eq_right_of_natDegree_lt (by simp),natDegree_X_pow]
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one,hh]; omega),hh]

end
end Burau4.Compass.Ray
