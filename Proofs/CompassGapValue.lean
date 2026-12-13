import Proofs.CompassSeamProjection

/-! The two orders in the complementary interval determine a
deleted P run exactly, even without knowing its residue. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

private theorem strip (n a : ℕ) (r : List Bool)
    (h : X^(List.replicate n true ++ r).length * bridge false false (List.replicate n true ++ r) =
         X^a * opposite (List.replicate n true ++ r)) :
    X^r.length * bridge false false r = X^a * opposite r := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih
    apply mul_left_cancel₀ (neg_ne_zero.mpr (X_ne_zero (R := ℤ)))
    rw [List.replicate_succ,List.cons_append,List.length_cons,bridge_left,opposite_cons,
      pow_succ',mul_neg,← neg_mul,← neg_mul,← mul_assoc] at h
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h

theorem Square.deleted {n : ℕ} {r : List Bool} (h : Square (List.replicate n true ++ r)) :
    X^r.length * bridge false false r =
      X^(high (List.replicate n true ++ r) * 2) * opposite r :=
  strip _ _ _ h.link_identity

theorem Square.deleted_order {n : ℕ} {r : List Bool} (h : Square (List.replicate n true ++ r)) :
    r.length + low false false r =
      high (List.replicate n true ++ r) * 2 + (opposite r).natTrailingDegree := by
  have hn := bridge_left_ne false r
  have hg : opposite r ≠ 0 := by
    intro hz
    have he := h.deleted
    rw [hz,mul_zero] at he
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hn he
  have he := congrArg natTrailingDegree h.deleted
  rwa [natTrailingDegree_mul (pow_ne_zero _ X_ne_zero) hn,
    natTrailingDegree_mul (pow_ne_zero _ X_ne_zero) hg,natTrailingDegree_X_pow,natTrailingDegree_X_pow] at he

theorem Square.forced {n : ℕ} {r : List Bool} (h : Square (List.replicate n true ++ r)) :
    4*n + 2*r.count true + 3*(opposite r).natTrailingDegree =
      r.length + 3 * low false false r := by
  have hc := h.closed
  have he := h.deleted_order
  simp [Closed,high] at hc he
  omega

theorem unique_gap {n m : ℕ} {r : List Bool} (h : Square (List.replicate n true ++ r))
    (g : Square (List.replicate m true ++ r)) : n = m := by
  have := h.forced
  have := g.forced
  omega

end
end Burau4.Compass
