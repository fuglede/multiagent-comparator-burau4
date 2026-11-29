module

public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

public section

/-! Positivity of the matching recurrences at the tied trace order. -/

namespace Burau4.ExteriorTraceMatchings

/-- Appending an edge to a path updates the values for its two last lengths. -/
@[expose] def pathStep (values : ℚ × ℚ) (weight : ℚ) : ℚ × ℚ :=
  (values.1 + weight * values.2, values.1)

theorem pathStep_bound (values : ℚ × ℚ) (weight : ℚ)
    (h : 0 < values.1 ∧ 0 < values.2 ∧ values.2 ≤ 2 * values.1)
    (hw : -(1 / 4 : ℚ) ≤ weight) :
    0 < (pathStep values weight).1 ∧
      0 < (pathStep values weight).2 ∧
      (pathStep values weight).2 ≤ 2 * (pathStep values weight).1 := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have bound := mul_le_mul_of_nonneg_right hw h₂.le
  simp only [pathStep]
  exact ⟨by linarith, h₁, by linarith⟩

theorem pathFold_bound (weights : List ℚ) (hweights : ∀ w ∈ weights, -(1 / 4 : ℚ) ≤ w)
    (values : ℚ × ℚ)
    (h : 0 < values.1 ∧ 0 < values.2 ∧ values.2 ≤ 2 * values.1) :
    let out := weights.foldl pathStep values
    0 < out.1 ∧ 0 < out.2 ∧ out.2 ≤ 2 * out.1 := by
  induction weights generalizing values with
  | nil => exact h
  | cons w ws ih =>
    exact ih (fun v hv => hweights v (List.mem_cons_of_mem w hv)) _
      (pathStep_bound values w h (hweights w (by simp)))

/-- The empty and one-vertex matchings both have value one. -/
theorem path_positive (weights : List ℚ) (hweights : ∀ w ∈ weights, -(1 / 4 : ℚ) ≤ w) :
    0 < (weights.foldl pathStep (1, 1)).1 :=
  (pathFold_bound weights hweights (1, 1) (by norm_num)).1

/-- Adding back the closing edge preserves positivity after bounding the two endpoint extensions. -/
theorem cycle_positive (middle extended path closing : ℚ)
    (hm : 0 < middle) (he : middle ≤ 2 * extended) (hp : extended ≤ 2 * path)
    (hc : -(1 / 4 : ℚ) < closing) :
    0 < path + closing * middle := by
  have bound := mul_lt_mul_of_pos_right hc hm
  linarith

theorem parallel_cycle_positive (first second : ℚ)
    (hf : -(1 / 4 : ℚ) < first) (hs : -(1 / 4 : ℚ) < second) :
    0 < 1 + first + second := by linarith

end Burau4.ExteriorTraceMatchings
