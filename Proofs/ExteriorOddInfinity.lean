module

public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring

public section

/-! Endpoint matching costs and the regular leading actions at infinity. -/

namespace Burau4.ExteriorOddInfinity

theorem matching_increment (a b k : ℤ) :
    a + (1-b+3*k) = 1+a-b+3*k := by omega

/-- At a delayed rise the incoming offset of two and the unit-run
correction are the same indicator for alternating adjacent weights. -/
theorem alternating_indicators (k : ℕ) : 2 + 3*k = 2 ↔ k = 0 := by omega

@[expose] def plane (σ u v : ℤ) : ℤ × ℤ × ℤ := (σ*v, u, v)

@[expose] def delayedLead (σ d x u v : ℤ) : ℤ × ℤ × ℤ :=
  (σ*u, u-σ*d*x+d*v, u)

theorem delayed_on_plane (σ d u v : ℤ) (hs : σ*σ = 1) :
    delayedLead σ d (σ*v) u v = plane σ u u := by
  simp only [delayedLead, plane, Prod.mk.injEq, true_and, and_true]
  calc
    u - σ*d*(σ*v) + d*v = u - (σ*σ)*d*v + d*v := by ring
    _ = u := by rw [hs]; ring

inductive Step where
  | delayed
  | single (sign : ℤˣ)

@[expose] def Step.act : Step → ℤ × ℤ → ℤ × ℤ
  | .delayed, (u, _) => (u, u)
  | .single s, (u, _) => (s.val*u, 0)

theorem Step.act_nonzero (step : Step) (p : ℤ × ℤ) (hp : p.1 ≠ 0) :
    (step.act p).1 ≠ 0 := by
  cases step with
  | delayed => exact hp
  | single s => exact mul_ne_zero (Units.ne_zero s) hp

theorem cyclic_product_nonzero (steps : List Step) (p : ℤ × ℤ) (hp : p.1 ≠ 0) :
    (steps.foldl (fun v step => step.act v) p).1 ≠ 0 := by
  induction steps generalizing p with
  | nil => exact hp
  | cons step rest ih => exact ih (step.act p) (step.act_nonzero p hp)

theorem pole_after_delays (factors delays weight : ℕ)
    (h_count : 0 < factors) (h_weight : factors ≤ weight)
    (h_delays : 2*delays ≤ factors) : delays < weight := by omega

end Burau4.ExteriorOddInfinity
