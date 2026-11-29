module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

public section

/-! Algebraic coefficient bounds for eliminating a moving first column. -/

namespace Burau4.ExteriorSquareRuns

/-- Subtract a pivot using the output of the old pivot line. -/
theorem eliminate_pivot_row {R : Type*} [CommRing R]
    (a₀ a₁ a₂ b₀ b₁ b₂ p q r x y z : R)
    (hp : b₀ + b₁ * p + b₂ * q = r * (a₀ + a₁ * p + a₂ * q)) :
    (b₀ * x + b₁ * y + b₂ * z) - r * (a₀ * x + a₁ * y + a₂ * z) =
      (b₁ - r * a₁) * (y - p * x) + (b₂ - r * a₂) * (z - q * x) := by
  calc
    _ = (b₀ + b₁ * p + b₂ * q - r * (a₀ + a₁ * p + a₂ * q)) * x +
        ((b₁ - r * a₁) * (y - p * x) + (b₂ - r * a₂) * (z - q * x)) := by ring
    _ = _ := by rw [hp, sub_self, zero_mul, zero_add]

/-- Constant and linear coefficients of the two residual coordinates. -/
@[ext] structure ResidualJet where
  y₀ : ℤ
  y₁ : ℤ
  w₀ : ℤ
  w₁ : ℤ

/-- Multiplication by the normalized residual matrix modulo degree two. -/
@[expose] def ResidualJet.step (v : ResidualJet) : ResidualJet :=
  ⟨v.y₀ + v.w₀, v.y₁ + v.w₁, -v.y₀, -v.y₁ + v.w₀⟩

@[expose] def ResidualJet.run : ℕ → ResidualJet → ResidualJet
  | 0, v => v
  | n + 1, v => (run n v).step

private theorem three_steps (v : ResidualJet) :
    v.step.step.step = ⟨-v.y₀, -v.y₁ - v.y₀ + v.w₀,
      -v.w₀, -v.w₁ - v.y₀ - 2 * v.w₀⟩ := by
  ext <;> simp [ResidualJet.step] <;> ring

/-- The initial jets from a positive square run with zero first constant. -/
theorem run_three_mul (m : ℕ) (c k : ℤ) :
    ResidualJet.run (3 * m) ⟨c, k, 0, c⟩ =
      ⟨(-1 : ℤ)^m * c, (-1 : ℤ)^m * (k + (m : ℤ) * c),
        0, (-1 : ℤ)^m * ((m : ℤ) + 1) * c⟩ := by
  induction m with
  | zero => simp [ResidualJet.run]
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 3 by omega]
    change (ResidualJet.run (3 * m) ⟨c, k, 0, c⟩).step.step.step = _
    rw [three_steps, ih]
    ext <;> simp [pow_succ] <;> ring

/-- The exceptional run residue leaves the first residual constant zero. -/
theorem run_three_mul_add_two (m : ℕ) (c k : ℤ) :
    ResidualJet.run (3 * m + 2) ⟨c, k, 0, c⟩ =
      ⟨0, (-1 : ℤ)^m * ((m : ℤ) + 1) * c,
        -((-1 : ℤ)^m * c), -((-1 : ℤ)^m * (k + (2 * (m : ℤ) + 2) * c))⟩ := by
  change (ResidualJet.run (3 * m) ⟨c, k, 0, c⟩).step.step = _
  rw [run_three_mul]
  ext <;> simp [ResidualJet.step]
  ring

/-- The second coordinate after the compensating exterior positive square survives. -/
theorem compensation_ne_zero (m : ℕ) (c k : ℤ) (hc : c ≠ 0) :
    let v := ResidualJet.run (3 * m + 2) ⟨c, k, 0, c⟩
    v.y₁ - v.w₀ ≠ 0 := by
  rw [run_three_mul_add_two]
  change (-1 : ℤ)^m * ((m : ℤ) + 1) * c - -((-1 : ℤ)^m * c) ≠ 0
  rw [show (-1 : ℤ)^m * ((m : ℤ) + 1) * c - -((-1 : ℤ)^m * c) =
      (-1 : ℤ)^m * ((m : ℤ) + 2) * c by ring]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (by omega)) hc

end Burau4.ExteriorSquareRuns
