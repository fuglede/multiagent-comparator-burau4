import Proofs.CompassRelationLength

/-! A sharper length bound, and an exact budget for free P runs. -/
namespace Burau4.Compass.OpenSlot
noncomputable section

variable {w : List Bool} {a k : ℕ}

theorem MinimalLine.budget (h : MinimalLine w) (hs : state w = .A)
    (hb : BoundedIdle w k) : idle w + k ≤ fromQ .D w * k := by
  obtain ⟨m,rfl⟩ := h.ends (le_trans (by decide) h.six)
  have he := OpenSlot.idle_bound (false::m) k hb
  simpa only [hs,ite_true,leading,add_zero,List.cons_append] using he

theorem MinimalLine.limit (h : MinimalLine w) (hp : link w = phase w a * disc) :
    BoundedIdle w (a+1) := by
  rintro l n r rfl
  exact h.idle_bound hp

theorem MinimalLine.budget_length (h : MinimalLine w) (hp : link w = phase w a * disc)
    (hb : BoundedIdle w k) :
    w.length ≤ w.count false + (w.count false / 2 - 1)*k + (9*a + w.count false)/8 := by
  obtain ⟨hs,ht⟩ := h.returns.signs hp
  have he := active_exact w
  have hf := q_balance w
  rw [hs,ht,State.credit] at he
  have hi := h.budget hs hb
  have hx : fromQ .D w * k ≤ (w.count false / 2 - 1)*k + k := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have := counts w
  omega

def shiftCap (q : ℕ) := q^2/3 - q

def signCap (q : ℕ) := q + (q / 2 - 1)*(shiftCap q + 1) + (9*shiftCap q + q)/8

theorem MinimalLine.sign_bound (h : MinimalLine w) : w.length ≤ signCap (w.count false) := by
  obtain ⟨a,hp⟩ := (carries_iff_phase _).mp h.returns
  have ha : a ≤ shiftCap (w.count false) := by
    have := h.returns.phase_bound hp
    unfold shiftCap
    omega
  apply (h.budget_length hp (h.limit hp)).trans
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) (by omega)

end
end Burau4.Compass.OpenSlot
