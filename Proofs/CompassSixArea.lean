import Proofs.CompassSignBudget

/-! At the limiting area with six Q steps every direction is used
exactly once. In particular a gap congruent to one modulo six
cannot separate two successive Q steps. -/
namespace Burau4.Compass.OpenSlot
noncomputable section

variable {w : List Bool} {a : ℕ}

theorem Carries.shift_mod (h : Carries w true) (hp : link w = phase w a * disc) :
    a % 4 = w.count false % 4 := by
  have he := deficit_eq w
  unfold deficit spread at he
  have hc := coord_mod w
  have hh := h.endpoint
  generalize misses w = m at hc he
  obtain ⟨x,y,z⟩ := m
  dsimp only at hc he
  rw [link_phase_index hp] at he
  have hd : 4 ∣ (x-y)^2 + (y-z)^2 + (z-x)^2 := by
    have hu {s : ℤ} (hs : 2 ∣ s) : 4 ∣ s^2 := by
      obtain ⟨b,rfl⟩ := hs
      exact ⟨b^2,by ring⟩
    exact dvd_add (dvd_add (hu (by omega)) (hu (by omega))) (hu (by omega))
  obtain ⟨b,hb⟩ := hd
  rw [hb] at he
  have hq : 4 ∣ 2*(w.count false : ℤ)^2 - 2*w.count false := by
    let m : ℤ := w.count false
    have ht : 2 ∣ m ∨ 2 ∣ m-1 := by omega
    change 4 ∣ 2*m^2 - 2*m
    rcases ht with ht|ht <;> obtain ⟨k,hk⟩ := ht
    · exact ⟨k*(m-1),by linear_combination 2*(m-1)*hk⟩
    · exact ⟨k*m,by linear_combination 2*m*hk⟩
  omega

theorem Carries.distinct (h : Carries w true) (hp : link w = phase w 6 * disc)
    (hq : w.count false = 6) : ∀ i, hist w i = 1 := by
  have he := h.area hp
  have hs := spread_nonneg w
  rw [hq] at he
  norm_num at he
  have ht : imbalance w = 0 := by
    by_contra ht
    have := sq_pos_of_ne_zero ht
    omega
  have hz : spread w = 0 := by rw [ht] at he; norm_num at he; omega
  have hb := h.balanced
  simp only [Hex.Balanced,Hex.h_hist] at hb
  have hc := hist_count w
  unfold imbalance at ht
  have hu : ∀ x y z : ℤ, (x-y)^2+(y-z)^2+(z-x)^2 = 0 → x=y ∧ y=z := by
    intro x y z h
    have ha := sq_nonneg (x-y)
    have hb := sq_nonneg (y-z)
    have hc := sq_nonneg (z-x)
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (by omega)),sub_eq_zero.mp (sq_eq_zero_iff.mp (by omega))⟩
  unfold spread at hz
  rw [hist_misses] at hz
  dsimp only at hz
  have := hu _ _ _ hz
  intro i
  fin_cases i <;> norm_num <;> omega

end
end Burau4.Compass.OpenSlot
