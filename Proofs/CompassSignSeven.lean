import Proofs.CompassSixGap

/-! The two smallest possible shifts can be separated at seven Q's.
The remaining one attains equality in the six-direction bound. -/
namespace Burau4.Compass.OpenSlot
noncomputable section

variable {w : List Bool} {a : ℕ}

theorem Carries.seven_width (h : Carries w true) (hq : w.count false = 7) :
    8 ≤ spread w := by
  have hh := h.endpoint
  have hc := coord_mod w
  have he := (misses_spec w).1
  unfold spread
  generalize misses w = v at he hc ⊢
  obtain ⟨x,y,z⟩ := v
  dsimp only at he hc ⊢
  have hu {s : ℤ} (hs : 2 ∣ s) : s = 0 ∨ 4 ≤ s^2 := by
    obtain ⟨k,rfl⟩ := hs
    by_cases hk : k = 0
    · simp [hk]
    · right
      have := Int.add_one_le_of_lt (sq_pos_of_ne_zero hk)
      rw [mul_pow]
      omega
  have hx := hu (show 2 ∣ x-y by omega)
  have hy := hu (show 2 ∣ y-z by omega)
  have hz := hu (show 2 ∣ z-x by omega)
  have := sq_nonneg (x-y)
  have := sq_nonneg (y-z)
  have := sq_nonneg (z-x)
  omega

theorem MinimalLine.at_seven (h : MinimalLine w) (hq : w.count false = 7)
    (hp : link w = phase w a * disc) :
    a = 7 ∧ spread w = 8 ∧ imbalance w ^ 2 = 1 ∧ badPairs w = 4 := by
  have hs := h.returns.seven_width hq
  have ht := h.returns.odd_cost (by omega)
  have ha := h.returns.area hp
  have hm := h.returns.shift_mod hp
  rw [hq] at ha hm
  norm_num at ha hm
  have he : a = 3 ∨ a = 7 := by omega
  rcases he with rfl|rfl
  · obtain ⟨hv,hu⟩ := h.returns.signs hp
    have hi := h.budget hv (h.limit hp)
    have hf := active_exact w
    have hg := q_balance w
    rw [hv,hu,State.credit] at hf
    simp only [hv,ite_true] at hg
    have := h.nineteen
    have := counts w
    omega
  · have he := deficit_eq w
    unfold deficit at he
    dsimp only at he
    rw [link_phase_index hp,hq] at he
    norm_num at he
    omega

end
end Burau4.Compass.OpenSlot
