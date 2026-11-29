module

public import Proofs.ExteriorLeadingPlanes
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! The rescaled leading action of a delayed positive separator. -/

namespace Burau4.ExteriorPairedSquareTrace

open ExteriorLeadingPlanes

/-- The plane whose third coordinate is the negative of the second, or zero. -/
@[expose] def plane (p : ℤ) (v : ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (v.1 + v.2, v.2, -p * v.2)

@[expose] def delayedLeading (m e p : ℤ) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (m * (v.1 - v.2.1) - e * v.2.2, -v.1 + v.2.1, p * (v.1 - v.2.1))

@[expose] def transfer (c δ : ℤ) : ℤ × ℤ → ℤ × ℤ := pairAction c δ (-1) 0

theorem delayedLeading_on_plane (m e p q : ℤ) (v : ℤ × ℤ) :
    delayedLeading m e p (plane q v) = plane p (transfer (m+1) (e*q) v) := by
  apply Prod.ext
  · simp [delayedLeading, plane, transfer, pairAction]
    ring
  · apply Prod.ext <;> simp [delayedLeading, plane, transfer, pairAction]

theorem transfer_one_injective (c : ℤ) : Function.Injective (transfer c 1) :=
  pairAction_injective c 1 (-1) 0 (by simp)

theorem transfer_one_preserves (c u y : ℤ) (hc : 2 ≤ c) (hu : 0 < u)
    (hy : -u ≤ y) :
    let v := transfer c 1 (u, y)
    0 < v.1 ∧ -v.1 ≤ v.2 ∧ v.2 ≤ 0 := by
  have hmul := mul_le_mul_of_nonneg_right hc hu.le
  simp [transfer, pairAction]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem transfer_zero_preserves (c u y : ℤ) (hc : 1 ≤ c) (hu : 0 < u) :
    let v := transfer c 0 (u, y)
    0 < v.1 ∧ -v.1 ≤ v.2 ∧ v.2 ≤ 0 := by
  have hmul := mul_le_mul_of_nonneg_right hc hu.le
  simp [transfer, pairAction]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The initial reset column and its first linear replacement have determinant minus one. -/
theorem reset_columns_det (a b c d first : ℤ) :
    let v := pairAction a b c d (first, -1)
    let w := pairAction a b c d (-1, 0)
    v.1*w.2 - v.2*w.1 = -(a*d-b*c) := by
  simp [pairAction]
  ring

theorem reset_cancellation_swap (a b c d first : ℤ) (h : a*d-b*c = 1)
    (hzero : (pairAction a b c d (first, -1)).1 = 0) :
    (pairAction a b c d (first, -1)).2 * (pairAction a b c d (-1, 0)).1 = 1 := by
  have hx := reset_columns_det a b c d first
  dsimp at hx
  rw [hzero, zero_mul, zero_sub, h] at hx
  omega

end Burau4.ExteriorPairedSquareTrace
