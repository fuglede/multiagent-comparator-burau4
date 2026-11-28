import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A determinant-one plane block cannot survive an involutive tail
that moves its fixed coordinate line across a nonisotropic vector. -/
namespace Burau4.PalindromicPlane

open Matrix

variable {R : Type*} [CommRing R]

private def plane (a b c d : R) : Matrix (Fin 2) (Fin 2) R := !![a, b; c, d]

private def form (s : R) : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, s]

private def block (a b c d : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, 0; 0, a, b; 0, c, d]

/-- The coefficients of a determinant-one plane isometry in the diagonal frame. -/
private theorem plane_coefficients (bar : R →+* R) {s a b c d : R}
    (hdet : a * d - b * c = 1)
    (hiso : (plane a b c d).transpose.map bar * form s * plane a b c d = form s) :
    d = bar a ∧ b = -s * bar c := by
  have hInv : plane a b c d * plane d (-b) (-c) a = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [plane, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hdet | ring
  have h := congrArg (fun M => M * plane d (-b) (-c) a) hiso
  change ((plane a b c d).transpose.map bar * form s * plane a b c d) *
    plane d (-b) (-c) a = form s * plane d (-b) (-c) a at h
  rw [Matrix.mul_assoc _ (plane a b c d), hInv, mul_one] at h
  have h00 := congrFun (congrFun h (0 : Fin 2)) (0 : Fin 2)
  have h01 := congrFun (congrFun h (0 : Fin 2)) (1 : Fin 2)
  simp [plane, form, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  constructor
  · exact h00.symm
  · linear_combination h01

variable [IsDomain R]

private theorem fix_plane (bar : R →+* R) (hinv : ∀ x, bar (bar x) = x)
    {s a c x y : R} (hs : bar s = s)
    (hx : a * x + (-s * bar c) * y = x)
    (hy : c * x + bar a * y = y)
    (hn : x * bar x + s * y * bar y ≠ 0) : a = 1 ∧ c = 0 := by
  have hxb := congrArg bar hx
  have hyb := congrArg bar hy
  simp only [map_add, map_mul, map_neg, hs, hinv] at hxb hyb
  have ha : (a - 1) * (x * bar x + s * y * bar y) = 0 := by
    linear_combination (bar x) * hx + (s * y) * hyb
  have hc : c * (x * bar x + s * y * bar y) = 0 := by
    linear_combination (bar x) * hy - y * hxb
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hn),
    (mul_eq_zero.mp hc).resolve_right hn⟩

/-- An involutive tail with a nonisotropic plane projection of its first column
forces a determinant-one plane factor to be trivial. -/
theorem identity_of_involutive_tail (bar : R →+* R) (hinv : ∀ x, bar (bar x) = x)
    {s a b c d : R} (hs : bar s = s)
    (V : Matrix (Fin 3) (Fin 3) R)
    (hdet : a * d - b * c = 1)
    (hiso : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R).transpose.map bar *
      !![1, 0; 0, s] * !![a, b; c, d] = !![1, 0; 0, s])
    (hV : V ^ 2 = 1)
    (hG : (!![1, 0, 0; 0, a, b; 0, c, d] * V) ^ 2 = 1)
    (hN : V 1 0 * bar (V 1 0) + s * V 2 0 * bar (V 2 0) ≠ 0) :
    (!![1, 0, 0; 0, a, b; 0, c, d] : Matrix (Fin 3) (Fin 3) R) = 1 := by
  change block a b c d = 1
  let K := block a b c d
  have hVV : V * V = 1 := by simpa only [pow_two] using hV
  have hGG : K * V * (K * V) = 1 := by simpa only [pow_two, K, block] using hG
  have h : K * V * K = V := calc
    _ = (K * V * K) * (V * V) := by rw [hVV, mul_one]
    _ = (K * V * (K * V)) * V := by simp only [mul_assoc]
    _ = V := by rw [hGG, one_mul]
  have hx := congrFun (congrFun h (1 : Fin 3)) (0 : Fin 3)
  have hy := congrFun (congrFun h (2 : Fin 3)) (0 : Fin 3)
  simp [K, block, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at hx hy
  obtain ⟨hd, hb⟩ := plane_coefficients bar hdet hiso
  subst d
  subst b
  obtain ⟨ha, hc⟩ := fix_plane bar hinv hs hx hy (by simpa [mul_assoc] using hN)
  subst a
  subst c
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block]

private def turnAtMinus : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 1, 0; -3, 0, -4; 2, 0, 3]

private def swapAtMinus : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 1, 0; 1, 0, 0; 0, 0, 1]

private theorem power_at_minus (n : ℕ) :
    turnAtMinus ^ n *ᵥ ![1, 0, 0] =
      ![1 - (n : ℤ)^2, -(n : ℤ) * ((n : ℤ) + 2), (n : ℤ) * ((n : ℤ) + 1)] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    ext i
    fin_cases i <;>
      simp [turnAtMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- At `t = -1`, the first column of a tail with `n` single turns. -/
theorem tail_at_minus (n : ℕ) :
    ((!![0, 1, 0; 1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ) *
      (!![0, 1, 0; -3, 0, -4; 2, 0, 3] : Matrix (Fin 3) (Fin 3) ℤ)^n) *ᵥ
      ![1, 0, 0] =
        ![-(n : ℤ) * ((n : ℤ) + 2), 1 - (n : ℤ)^2, (n : ℤ) * ((n : ℤ) + 1)] := by
  change (swapAtMinus * turnAtMinus ^ n) *ᵥ ![1, 0, 0] = _
  rw [← Matrix.mulVec_mulVec, power_at_minus]
  ext i
  fin_cases i <;> simp [swapAtMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The specialized plane projection of the first column has nonzero norm
for every positive number of single turns. -/
theorem tail_plane_norm_at_minus_ne_zero {n : ℕ} (hn : 0 < n) :
    (1 - (n : ℤ)^2)^2 - 2 * ((n : ℤ) * ((n : ℤ) + 1))^2 ≠ 0 := by
  have h : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hp : (3 : ℤ) ≤ (n : ℤ) * ((n : ℤ) + 2) := by
    nlinarith [sq_nonneg ((n : ℤ) - 1)]
  have he : (1 - (n : ℤ)^2)^2 - 2 * ((n : ℤ) * ((n : ℤ) + 1))^2 =
      1 - ((n : ℤ) * ((n : ℤ) + 2))^2 := by ring
  rw [he]
  nlinarith [sq_nonneg ((n : ℤ) * ((n : ℤ) + 2) - 3)]

end Burau4.PalindromicPlane
