module

public import Proofs.ExteriorSquareRuns
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

public section

/-! The area of the constant and linear residual coefficients controls square-run collisions. -/

namespace Burau4.ExteriorSquareRuns

/-- Twice the oriented area of the residual jet after a first-order shear. -/
@[expose] def ResidualJet.area (v : ResidualJet) : ℤ :=
  2 * (v.y₀ * v.w₁ - v.w₀ * v.y₁) + v.w₀ ^ 2

/-- The residual jet for two unit turns enclosing a run of square triples. -/
@[expose] def ResidualJet.pairedUnit (m k : ℤ) (v : ResidualJet) : ResidualJet :=
  ⟨v.y₀, v.y₁ + m * v.y₀, v.w₀ - m * v.y₀,
    v.w₁ - m * v.y₁ + k * v.y₀ + 2 * m * v.w₀⟩

/-- The jet for a run of square turns with one extra weight at each end. -/
@[expose] def ResidualJet.pairedWeight (m a k : ℤ) (v : ResidualJet) : ResidualJet :=
  ⟨m * v.y₀ - v.w₀, m * v.y₁ - v.w₁ + (a * m + k) * v.y₀ - (2 * m + 1) * v.w₀,
    v.y₀, v.y₁ + (a + 2 * m + 1) * v.y₀ - v.w₀⟩

theorem ResidualJet.area_neg (v : ResidualJet) :
    (⟨-v.y₀, -v.y₁, -v.w₀, -v.w₁⟩ : ResidualJet).area = v.area := by
  simp [ResidualJet.area]

theorem ResidualJet.area_step (v : ResidualJet) :
    v.step.area = v.area + (v.y₀ + v.w₀) ^ 2 := by
  simp [ResidualJet.area, ResidualJet.step]
  ring

theorem ResidualJet.area_le_step (v : ResidualJet) : v.area ≤ v.step.area := by
  rw [v.area_step]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem ResidualJet.area_pairedUnit (v : ResidualJet) (m k : ℤ)
    (hk : 2 * k = m - 3 * m ^ 2) :
    (v.pairedUnit m k).area = v.area + m * v.y₀ ^ 2 := by
  calc
    _ = v.area + (2 * k + 3 * m ^ 2) * v.y₀ ^ 2 := by
      simp [ResidualJet.area, ResidualJet.pairedUnit]
      ring
    _ = _ := by rw [hk]; ring

theorem ResidualJet.area_le_pairedUnit (v : ResidualJet) (m k : ℤ)
    (hm : 0 ≤ m) (hk : 2 * k = m - 3 * m ^ 2) :
    v.area ≤ (v.pairedUnit m k).area := by
  rw [v.area_pairedUnit m k hk]
  exact le_add_of_nonneg_right (mul_nonneg hm (sq_nonneg _))

theorem ResidualJet.area_pairedWeight (v : ResidualJet) (m a k : ℤ)
    (hk : 2 * k = 3 * m ^ 2 - m) :
    (v.pairedWeight m a k).area =
      v.area + (v.w₀ - (m + a) * v.y₀) ^ 2 + (3 * m + 1 - 2 * m * a - a ^ 2) * v.y₀ ^ 2 := by
  calc
    _ = v.area + (v.w₀ - (m + a) * v.y₀) ^ 2 +
        (4 * m ^ 2 + 2 * m + 1 - 2 * k - (m + a) ^ 2) * v.y₀ ^ 2 := by
      simp [ResidualJet.area, ResidualJet.pairedWeight]
      ring
    _ = _ := by rw [hk]; ring

theorem ResidualJet.area_le_pairedWeight (v : ResidualJet) (m a k : ℤ)
    (hm : 0 ≤ m) (ha : a = 0 ∨ a = 1) (hk : 2 * k = 3 * m ^ 2 - m) :
    v.area ≤ (v.pairedWeight m a k).area := by
  have h : 0 ≤ 3 * m + 1 - 2 * m * a - a ^ 2 := by
    rcases ha with ha | ha <;> rw [ha] <;> omega
  rw [v.area_pairedWeight m a k hk, add_assoc]
  exact le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (mul_nonneg h (sq_nonneg _)))

/-- Area inequalities compose in action order. -/
theorem ResidualJet.area_le_foldl (steps : List (ResidualJet → ResidualJet))
    (h : ∀ f ∈ steps, ∀ v, v.area ≤ (f v).area) (v : ResidualJet) :
    v.area ≤ (steps.foldl (fun w f => f w) v).area := by
  induction steps generalizing v with
  | nil => exact le_rfl
  | cons f fs ih =>
    exact (h f (by simp) v).trans
      (ih (fun g hg => h g (List.mem_cons_of_mem f hg)) (f v))

/-- The residual jet of a single negative unit turn after extracting one power of t. -/
@[expose] def ResidualJet.unitStep (v : ResidualJet) : ResidualJet :=
  ⟨0, v.y₀ + v.w₀, v.y₀, v.y₁ - v.w₀⟩

theorem ResidualJet.area_unitStep_of_opposite (v : ResidualJet)
    (h : v.y₀ + v.w₀ = 0) : v.unitStep.area = v.y₀ ^ 2 := by
  simp [ResidualJet.area, ResidualJet.unitStep, h]

/-- Nonnegative area prevents the cancellation at a zero first constant. -/
theorem ResidualJet.recovery_ne_zero_of_area (v : ResidualJet) (hy : v.y₀ = 0)
    (hw : v.w₀ ≠ 0) (ha : 0 ≤ v.area) : v.y₁ - v.w₀ ≠ 0 := by
  intro zero
  have hw₁ : v.y₁ = v.w₀ := sub_eq_zero.mp zero
  have hr : v.area = -(v.w₀ ^ 2) := by simp [ResidualJet.area, hy, hw₁]; ring
  rw [hr] at ha
  exact (not_le_of_gt (sq_pos_of_ne_zero hw)) (neg_nonneg.mp ha)

/-- A collision in the constant pair leaves a nonzero linear recovery coefficient. -/
theorem ResidualJet.recovery_ne_zero (v : ResidualJet) (c k d : ℤ)
    (hd : d = 0 ∨ d = c) (hy : v.y₀ = 0)
    (hw : v.w₀ ≠ 0) (ha : (⟨c, k, 0, d⟩ : ResidualJet).area ≤ v.area) :
    v.y₁ - v.w₀ ≠ 0 := by
  apply v.recovery_ne_zero_of_area hy hw
  have hcd : 0 ≤ c * d := by
    rcases hd with h | h
    · simp [h]
    · rw [h]
      exact mul_self_nonneg c
  calc
    _ ≤ 2 * (c * d) := mul_nonneg (by decide) hcd
    _ = (⟨c, k, 0, d⟩ : ResidualJet).area := by simp [ResidualJet.area]
    _ ≤ v.area := ha

end Burau4.ExteriorSquareRuns
