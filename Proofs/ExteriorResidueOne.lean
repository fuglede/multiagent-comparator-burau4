module

public import Proofs.ExteriorSquareRuns
import Mathlib.Tactic.Ring

public section

/-! The two successive unit delays in the residue-one square run. -/

namespace Burau4.ExteriorSquareRuns

theorem ResidualJet.run_three_mul_coefficients (v : ResidualJet) (m : ℕ) :
    v.run (3 * m) =
      ⟨(-1 : ℤ)^m * v.y₀,
        (-1 : ℤ)^m * (v.y₁ + (m : ℤ) * (v.y₀ - v.w₀)),
        (-1 : ℤ)^m * v.w₀,
        (-1 : ℤ)^m * (v.w₁ + (m : ℤ) * (v.y₀ + 2 * v.w₀))⟩ := by
  induction m with
  | zero => simp [ResidualJet.run]
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 3 by omega]
    change (v.run (3 * m)).step.step.step = _
    rw [ih]
    ext <;> simp [ResidualJet.step, pow_succ] <;> ring

/-- The leading pair and first linear coefficient before the second unit.
The input here already has the extra factor from the first unit removed. -/
theorem residueOne_double_delay (w w₁ y₂ : ℤ) (m : ℕ) :
    let v : ResidualJet := ⟨w, w₁ - w, -w, y₂ - w₁⟩
    let u := v.run (3 * m + 1)
    u.y₀ = 0 ∧ u.w₀ = -((-1 : ℤ)^m * w) ∧
      u.y₁ = (-1 : ℤ)^m * (y₂ + ((m : ℤ) - 1) * w) := by
  let v : ResidualJet := ⟨w, w₁ - w, -w, y₂ - w₁⟩
  change (v.run (3 * m)).step.y₀ = _ ∧
    (v.run (3 * m)).step.w₀ = _ ∧ (v.run (3 * m)).step.y₁ = _
  rw [v.run_three_mul_coefficients m]
  simp [v, ResidualJet.step]
  ring

theorem residueOne_end_squares (w y₂ k l : ℤ) (m : ℕ) :
    let v : ResidualJet := ⟨-((-1 : ℤ)^m * w), k,
      (-1 : ℤ)^m * (y₂ + (m : ℤ) * w), l⟩
    v.step.y₀ = (-1 : ℤ)^m * (y₂ + ((m : ℤ) - 1) * w) ∧
      v.step.step.y₀ = (-1 : ℤ)^m * (y₂ + (m : ℤ) * w) := by
  simp [ResidualJet.step]
  ring

theorem residueOne_two_squares_ne_zero (m : ℕ) (w y₂ : ℤ)
    (hw : w ≠ 0) (hy : y₂ = w ∨ y₂ = 2 * w) :
    (-1 : ℤ)^m * (y₂ + (m : ℤ) * w) ≠ 0 := by
  apply mul_ne_zero (pow_ne_zero _ (by decide))
  rcases hy with h | h
  · rw [h, show w + (m : ℤ) * w = ((m : ℤ) + 1) * w by ring]
    exact mul_ne_zero (by omega) hw
  · rw [h, show 2 * w + (m : ℤ) * w = ((m : ℤ) + 2) * w by ring]
    exact mul_ne_zero (by omega) hw

/-- The quadratic recovery coefficient in the case of one final triple
and incoming linear coefficient equal to the negative second constant. -/
theorem residueOne_quadratic_recovery (w w₁ y₂ : ℤ) (m : ℕ) :
    let v : ResidualJet := ⟨w, w₁ - 2 * w, -2 * w, y₂ - w₁⟩
    let z := v.run (3 * m + 1)
    let jY₁ := z.y₀ + z.w₀
    let jY₂ := z.y₁ + z.w₁ - z.w₀
    let jW₀ := z.y₀
    let jW₁ := z.y₁ - z.w₀
    let y₂' := jY₂ + jY₁ - jW₁
    let w₁' := jW₁ + 2 * jW₀
    y₂' - w₁' - jW₀ = (-1 : ℤ)^m * (-(y₂ + w₁) + (2 - 3 * (m : ℤ)) * w) := by
  have h (v : ResidualJet) : v.run (3 * m + 1) = (v.run (3 * m)).step := rfl
  simp only [h, ResidualJet.run_three_mul_coefficients, ResidualJet.step]
  ring

end Burau4.ExteriorSquareRuns
