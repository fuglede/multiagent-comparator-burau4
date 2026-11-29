module

public import Proofs.ExteriorMixedSquareRuns
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

public section

/-! Residual entry and exit calculations for padding by a positive unit turn. -/

namespace Burau4.ExteriorSquareRuns

/-- Residual coefficients after a positive unit when the incoming first constant is nonzero. -/
@[expose] def positiveUnitJet (a b c : ℤ) : ResidualJet :=
  ⟨-a, -b + a - c, a, b⟩

theorem positiveUnitJet_area (a b c : ℤ) : (positiveUnitJet a b c).area = 2 * a * c - a ^ 2 := by
  simp [positiveUnitJet, ResidualJet.area]
  ring

theorem positiveUnitJet_weight_area (a b m k : ℤ)
    (hk : 2 * k = 3 * m ^ 2 - m) :
    ((positiveUnitJet a b 0).pairedWeight m 1 k).area =
      (m + 1) * (m + 3) * a ^ 2 + m * a ^ 2 := by
  rw [(positiveUnitJet a b 0).area_pairedWeight m 1 k hk, positiveUnitJet_area]
  simp [positiveUnitJet]
  ring

theorem positiveUnitJet_weight_area_nonneg (a b m k : ℤ) (hm : 0 ≤ m)
    (hk : 2 * k = 3 * m ^ 2 - m) :
    0 ≤ ((positiveUnitJet a b 0).pairedWeight m 1 k).area := by
  rw [positiveUnitJet_weight_area a b m k hk]
  exact add_nonneg
    (mul_nonneg (mul_nonneg (by omega) (by omega)) (sq_nonneg _))
    (mul_nonneg hm (sq_nonneg _))

theorem ResidualJet.run_three_mul_constants (v : ResidualJet) (m : ℕ) :
    (v.run (3 * m)).y₀ = (-1 : ℤ)^m * v.y₀ ∧
    (v.run (3 * m)).w₀ = (-1 : ℤ)^m * v.w₀ := by
  induction m with
  | zero => simp [ResidualJet.run]
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 3 by omega]
    change ((v.run (3 * m)).step.step.step).y₀ = (-1 : ℤ)^(m + 1) * v.y₀ ∧
      ((v.run (3 * m)).step.step.step).w₀ = (-1 : ℤ)^(m + 1) * v.w₀
    simp only [ResidualJet.step, pow_succ]
    rw [ih.1, ih.2]
    constructor <;> ring

/-- Opposite residual constants give positive area after triples and one negative unit. -/
theorem ResidualJet.unitStep_after_triples (v : ResidualJet) (m : ℕ)
    (hv : v.y₀ + v.w₀ = 0) :
    let w := (v.run (3 * m)).unitStep
    w.area = v.y₀ ^ 2 ∧ w.y₀ = 0 ∧ w.w₀ = (-1 : ℤ)^m * v.y₀ := by
  have ⟨hy, hw⟩ := v.run_three_mul_constants m
  have hop : (v.run (3 * m)).y₀ + (v.run (3 * m)).w₀ = 0 := by
    rw [hy, hw, ← mul_add, hv, mul_zero]
  have hs : ((-1 : ℤ)^m)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm m 2, pow_mul, show (-1 : ℤ)^2 = 1 by decide, one_pow]
  refine ⟨?_, rfl, hy⟩
  rw [ResidualJet.area_unitStep_of_opposite _ hop, hy, mul_pow, hs, one_mul]

/-- A vertical residual recovers a first coefficient at the next degree. -/
theorem ResidualJet.unitStep_at_vertical (v : ResidualJet) (hy : v.y₀ = 0) :
    v.unitStep.y₀ = 0 ∧ v.unitStep.w₀ = 0 ∧ v.unitStep.y₁ = v.w₀ := by
  simp [ResidualJet.unitStep, hy]

end Burau4.ExteriorSquareRuns
