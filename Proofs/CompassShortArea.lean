import Proofs.CompassLineEnds

/-! Odd perimeter forces a nonzero alternating imbalance.
At perimeter five the three widths must also be unequal. -/
namespace Burau4.Compass.OpenSlot
open Polynomial
noncomputable section

variable {w : List Bool} {a : ℕ}

theorem Carries.odd_cost (h : Carries w true) (hq : w.count false % 2 = 1) :
    1 ≤ imbalance w ^ 2 := by
  have hb := h.balanced
  simp only [Hex.Balanced,Hex.h_hist] at hb
  have := hist_count w
  have ht : imbalance w ≠ 0 := by unfold imbalance; omega
  exact Int.add_one_le_of_lt (sq_pos_of_ne_zero ht)

theorem spread_nonneg (w : List Bool) : 0 ≤ spread w := by
  unfold spread
  obtain ⟨x,y,z⟩ := misses w
  dsimp only
  positivity

theorem Carries.four (h : Carries w true) (hq : 0 < w.count false)
    (hp : link w = phase w a * disc) : 4 ≤ w.count false := by
  have he := h.phase_bound hp
  by_contra! hh
  have ht : w.count false = 3 := by
    nlinarith
  have hi := h.area hp
  have hc := h.odd_cost (by omega)
  rw [ht] at hi
  norm_num at hi
  have := spread_nonneg w
  omega

theorem Carries.five (h : Carries w true) (hq : w.count false = 5) : spread w = 8 := by
  have hc := coord_mod w
  have hh := h.endpoint
  have he := (misses_spec w).1
  unfold spread
  rw [hist_misses] at he hc ⊢
  dsimp only at he hc ⊢
  generalize hx : (hist w 2 : ℤ)+hist w 5 = x at *
  generalize hy : (hist w 0 : ℤ)+hist w 3 = y at *
  generalize hz : (hist w 1 : ℤ)+hist w 4 = z at *
  have ht : x = 1 ∧ y = 1 ∧ z = 3 ∨ x = 1 ∧ y = 3 ∧ z = 1 ∨ x = 3 ∧ y = 1 ∧ z = 1 := by
    omega
  rcases ht with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num

theorem Carries.short (h : Carries w true) (hq : w.count false ≤ 5)
    (hp : link w = phase w a * disc) : a ≤ 1 := by
  by_cases hh : w.count false = 5
  · have hi := h.area hp
    have hc := h.odd_cost (by omega)
    rw [h.five hh,hh] at hi
    norm_num at hi
    omega
  have := h.phase_bound hp
  have : w.count false ≤ 4 := by omega
  nlinarith

end
end Burau4.Compass.OpenSlot
