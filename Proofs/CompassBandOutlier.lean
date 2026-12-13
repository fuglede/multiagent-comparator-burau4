import Proofs.CompassBandConjugate

/-! A label outside the two vertex levels has a nonzero transverse derivative. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Matrix

def powerB (j : ℤ) := V (crossGen^j)

theorem first_col (j : ℤ) :
    powerB j 0 0 = 1-j^2 ∧ powerB j 1 0 = j*(2-j) ∧ powerB j 2 0 = j*(j-1) := by
  induction j using Int.induction_on with
  | zero => simp [powerB,V_one]
  | succ n ih =>
    rw [show powerB ((n:ℤ)+1) = L * powerB n by
      rw [powerB,add_comm,zpow_add,zpow_one,V_mul,cross_V.1]; rfl]
    simp [L,Matrix.mul_apply,Fin.sum_univ_three,ih.1,ih.2.1,ih.2.2]
    constructor <;> first | ring1 | constructor <;> ring
  | pred n ih =>
    rw [show powerB (-(n:ℤ)-1) = Linv * powerB (-n) by
      rw [powerB,sub_eq_add_neg,add_comm,zpow_add,zpow_neg_one,V_mul,cross_V.2]; rfl]
    simp [Linv,Matrix.mul_apply,Fin.sum_univ_three,ih.1,ih.2.1,ih.2.2]
    constructor <;> first | ring1 | constructor <;> ring

def bottom (j : ℤ) (i : Fin 3) := powerB j 1 i + powerB j 2 i

theorem bottom_row (j : ℤ) : bottom j 0 = j ∧ bottom j 1 = 1+j ∧ bottom j 2 = 1+2*j := by
  induction j using Int.induction_on with
  | zero => simp [bottom,powerB,V_one]
  | succ n ih =>
    have he : powerB ((n:ℤ)+1) = powerB n * L := by
      rw [powerB,zpow_add_one,V_mul,cross_V.1]; rfl
    simp [bottom,he,L,Matrix.mul_apply,Fin.sum_univ_three] at ih ⊢
    omega
  | pred n ih =>
    have he : powerB (-(n:ℤ)-1) = powerB (-n) * Linv := by
      rw [powerB,zpow_sub_one,V_mul,cross_V.2]; rfl
    simp [bottom,he,Linv,Matrix.mul_apply,Fin.sum_univ_three] at ih ⊢
    omega

theorem gen_projection (j k : ℤ) :
    D (generator j k) 1 0 + D (generator j k) 2 0 = 3*k*j*(1-j) := by
  obtain ⟨a,b,c⟩ := first_col j
  obtain ⟨e,f,_⟩ := bottom_row (-j)
  unfold bottom at e f
  rw [gen_slope]
  change ((powerB (-j) * J0 k * powerB j) 1 0 + (powerB (-j) * J0 k * powerB j) 2 0) = _
  simp [J0,Matrix.mul_apply,Fin.sum_univ_three,a,b,c]
  linear_combination (-k * (1-j^2)) * e + (k*j*(2-j)) * f

theorem transverse {j k : ℤ} (hj : j ≠ 0) (hh : j ≠ 1) (hk : k ≠ 0) :
    D (generator j k) 1 0 + D (generator j k) 2 0 ≠ 0 := by
  rw [gen_projection]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hk) hj) (sub_ne_zero.mpr hh.symm)

end
end Burau4.Compass.Signal.Band
