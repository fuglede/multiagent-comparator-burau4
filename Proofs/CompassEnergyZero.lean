import Proofs.CompassSlotCriterion

/-! The cleared polynomial pairing inherits anisotropy from the
integral Laurent form. -/
namespace Burau4.Compass
open Polynomial LaurentPolynomial
noncomputable section

theorem incl_reflect {n : ℕ} {p : ℤ[X]} (hd : p.natDegree ≤ n) :
    incl (reflect n p) = u^n * invert (incl p) := by
  refine Polynomial.induction_with_natDegree_le (fun f : ℤ[X] =>
    incl (reflect n f) = u^n * invert (incl f)) n ?_ ?_ ?_ p hd
  · simp
  · intro j a _ hj
    have hc : invert (incl (Polynomial.C a)) = incl (Polynomial.C a) := by
      rw [show Polynomial.C a = (a : ℤ[X]) by simp]
      simp
    have hi : invert u = z := by simp [u,z,t]
    rw [reflect_C_mul_X_pow,revAt_le hj,map_mul,map_mul,map_pow,map_pow,incl_X,map_mul,hc,
      map_pow,hi]
    have he : u^n * z^j = u^(n-j) := by
      conv_lhs => lhs; rw [← Nat.sub_add_cancel hj,pow_add]
      rw [mul_assoc,← mul_pow,uz,one_pow,mul_one]
    rw [← he]
    ring
  · intro f g _ _ hf hg
    rw [reflect_add,map_add,hf,hg,map_add,map_add,mul_add]

def colNorm (A : PM) : R :=
  LaurentNorm.norm (incl (A 1 0 + A 2 0))
    (incl (A 1 0 + X * A 2 0 + (1+X)*A 0 0)) (incl (A 0 0))

theorem energy_laurent {A : PM} {n : ℕ} (hd : ∀ i j, (A i j).natDegree ≤ n) :
    incl (energy A (reflectM n A)) = u^(n+1) * colNorm A := by
  have hi : invert u = z := by simp [u,z,t]
  have hs : LaurentNorm.s = -(u+z) := by simp [LaurentNorm.s,u,z,t,add_comm]
  have hu : u*z = 1 := uz
  simp only [energy,colNorm,LaurentNorm.norm,LaurentNorm.scalar,reflectM,Matrix.map_apply,
    map_add,map_sub,map_mul,map_one,map_pow,incl_X,incl_reflect (hd _ _),hi,hs,pow_succ u n]
  generalize u^n = k
  linear_combination k * (incl (A 0 0) * invert (incl (A 0 0)) -
    (incl (A 1 0) + u * incl (A 2 0) + (1+u)*incl (A 0 0)) *
      (invert (incl (A 2 0)) + invert (incl (A 0 0)))) * hu

theorem energy_zero {A : PM} {n : ℕ} (hd : ∀ i j, (A i j).natDegree ≤ n)
    (he : energy A (reflectM n A) = 0) : ∀ i, A i 0 = 0 := by
  have hh := energy_laurent hd
  rw [he,map_zero] at hh
  have hu := (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ (left_ne_zero_of_mul_eq_one uz))
  obtain ⟨ha,hb,hc⟩ := LaurentNorm.anisotropic hu
  rw [map_eq_zero_iff incl incl_injective] at ha hb hc
  have hn : (X-1 : ℤ[X]) ≠ 0 := by intro h; simpa using congrArg (eval (0 : ℤ)) h
  have h₂ : A 2 0 = 0 := by
    apply mul_left_cancel₀ hn
    rw [mul_zero]
    linear_combination hb - ha - (1+X)*hc
  rw [h₂,add_zero] at ha
  intro i
  fin_cases i <;> assumption

end
end Burau4.Compass
