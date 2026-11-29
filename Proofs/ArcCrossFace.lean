import Proofs.IntegralEdgePlane
import Mathlib.Data.ZMod.Basic

/-! The integral Laurent norm step for two arcs sharing a face at
different endpoint pairs. -/

namespace Burau4.ArcCrossFace

open LaurentPolynomial

private noncomputable abbrev u : R := T (-1)

private noncomputable def lowerFactor : R := 1 + u + u ^ 2
private noncomputable def upperFactor : R := 1 + t + t ^ 2

private theorem t_mul_u : t * u = 1 := by
  change T 1 * T (-1) = (1 : R)
  rw [← T_add]
  exact T_zero

private theorem lower_mul_t_sq : lowerFactor * t ^ 2 = upperFactor := by
  calc
    _ = t ^ 2 + t * (t * u) + (t * u) ^ 2 := by unfold lowerFactor; ring
    _ = _ := by rw [t_mul_u]; unfold upperFactor; ring

private theorem invert_lower : invert lowerFactor = upperFactor := by
  simp [lowerFactor, upperFactor, t]

private theorem coordinate_norm_one (q : R)
    (h : q + t ^ 2 * invert q + upperFactor * q * invert q = 0) :
    (1 + lowerFactor * q) * invert (1 + lowerFactor * q) = 1 := by
  rw [map_add, map_one, map_mul, invert_lower]
  calc
    _ = 1 + lowerFactor * q + upperFactor * invert q +
        lowerFactor * upperFactor * q * invert q := by ring
    _ = 1 + lowerFactor * (q + t ^ 2 * invert q + upperFactor * q * invert q) := by
      nth_rw 1 [← lower_mul_t_sq]
      ring
    _ = 1 := by rw [h, mul_zero, add_zero]

private def twoAtSeven : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

private noncomputable def atSeven : R →+* ZMod 7 :=
  LaurentPolynomial.eval₂ (Int.castRingHom _) twoAtSeven

private theorem atSeven_lower : atSeven lowerFactor = 0 := by
  simp only [lowerFactor, map_add, map_one, map_pow, atSeven, eval₂_T]
  decide

private theorem two_pow_residue (k : ℤ) :
    twoAtSeven ^ k = twoAtSeven ^ (k % 3) := by
  have h : twoAtSeven ^ (3 : ℤ) = 1 := by
    apply Units.ext
    decide
  calc
    _ = twoAtSeven ^ (k % 3 + 3 * (k / 3)) := by
      congr 1
      omega
    _ = _ := by rw [zpow_add, zpow_mul, h, one_zpow, mul_one]

private theorem atSeven_T (k : ℤ) : atSeven (T k) = (twoAtSeven ^ (k % 3)).val := by
  rw [atSeven, eval₂_T, two_pow_residue]

private theorem mod_three (k : ℤ) : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by
  omega

private theorem one_of_mod_pow {k : ℤ} (h : atSeven (T k) = 1) : k % 3 = 0 := by
  rw [atSeven_T] at h
  rcases mod_three k with he | he | he
  · exact he
  · rw [he] at h
    exact ((by decide : (twoAtSeven ^ (1 : ℤ)).val ≠ 1) h).elim
  · rw [he] at h
    exact ((by decide : (twoAtSeven ^ (2 : ℤ)).val ≠ 1) h).elim

private theorem not_neg_mod_pow (k : ℤ) : atSeven (-T k) ≠ 1 := by
  rw [map_neg, atSeven_T]
  rcases mod_three k with he | he | he <;> rw [he] <;> decide

/-- A norm-one Laurent coordinate congruent to one modulo
(1+t^{-1}+t^{-2}) is a power of (t^3). -/
theorem coordinate_is_cube_power (q : R)
    (h : q + t ^ 2 * invert q + upperFactor * q * invert q = 0) :
    ∃ k : ℤ, 1 + lowerFactor * q = T (3 * k) := by
  let x : R := 1 + lowerFactor * q
  have hx : x * invert x = 1 := coordinate_norm_one q h
  have hm : atSeven x = 1 := by simp [x, atSeven_lower]
  rcases EdgePlane.unit_two_axis x 0 (by simpa using hx) with ⟨_, k, hk | hk⟩ | ⟨h0, _⟩
  · have hrem : k % 3 = 0 := one_of_mod_pow (hk ▸ hm)
    have hk' : k = 3 * (k / 3) := by omega
    exact ⟨k / 3, hk.trans (congrArg T hk')⟩
  · exact (not_neg_mod_pow k (hk ▸ hm)).elim
  · simp [h0] at hx


/-- Evaluate the original Squier form on a column in the
consecutive-difference basis. -/
noncomputable def gramNorm (x y z : R) : R :=
  -(1+t) * (invert x * x + invert y * y + invert z * z) +
    invert x * y + t * invert y * x + invert y * z + t * invert z * y

private theorem gram_axis (q : R) :
    gramNorm (1 + lowerFactor * q) ((1+u) * q) q =
      -(1+t) - (1+t) * (1+u^2) * (q + t^2 * invert q + upperFactor * q * invert q) := by
  have hu : invert u = t := by simp [t]
  simp only [gramNorm, map_add, map_mul, map_one, hu, invert_lower]
  unfold lowerFactor upperFactor
  let r := invert q
  change _ = -(1+t) - (1+t) * (1+u^2) * (q + t^2 * r + (1+t+t^2) * q * r)
  linear_combination (-q*r*t^2 + q*r*t*u - q*r*t + q*r*u - q +
    r*t^2*u + r*t*u + r*t + r) * t_mul_u

/-- A first-axis norm on the affine line determined by the middle
half twist and the outside fixed plane forces a cube-power coordinate. -/
theorem coordinate_is_cube_power_of_gram (q : R)
    (hq : gramNorm (1 + lowerFactor * q) ((1+u) * q) q = -(1+t)) :
    ∃ k : ℤ, 1 + lowerFactor * q = T (3*k) := by
  rw [gram_axis] at hq
  have hf : (1+t) * (1+u^2) ≠ (0 : R) := by
    intro he
    have h := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) he
    norm_num [t, eval₂_T] at h
  have hz : (1+t) * (1+u^2) * (q + t^2 * invert q + upperFactor * q * invert q) = 0 := by
    linear_combination -hq
  exact coordinate_is_cube_power q ((mul_eq_zero.mp hz).resolve_left hf)

end Burau4.ArcCrossFace
