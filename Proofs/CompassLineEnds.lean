import Proofs.CompassHexMoment
import Proofs.CompassGapSum

/-! Boundary P's can be stripped. Every intervening P gap is
bounded by the return shift plus two, with no bound on run count. -/
namespace Burau4.Compass.OpenSlot
open Polynomial
noncomputable section

variable {w : List Bool} {a : ℕ}

theorem MinimalLine.first (h : MinimalLine (true :: w)) : False := by
  obtain ⟨i,hi⟩ := (carries_iff_phase _).mp h.returns
  simp [link,bridge_left,phase,pow_succ] at hi
  have hw := (carries_iff_phase w).mpr ⟨i,by simpa [link,phase] using hi⟩
  have := h.shortest w (by simpa using h.hasQ) hw (by simp) (by simp)
  simp at this

theorem MinimalLine.last (h : MinimalLine (w ++ [true])) : False := by
  obtain ⟨i,hi⟩ := (carries_iff_phase _).mp h.returns
  simp [link,bridge_right,phase,pow_succ] at hi
  have hw := (carries_iff_phase w).mpr ⟨i,by simpa [link,phase] using hi⟩
  have := h.shortest w (by simpa using h.hasQ) hw (by simp) (by simp)
  simp at this

theorem MinimalLine.ends (h : MinimalLine w) (hq : 2 ≤ w.count false) :
    ∃ m, w = false :: (m ++ [false]) := by
  cases w with
  | nil => simp at hq
  | cons d w =>
    cases d
    · induction w using List.reverseRecOn with
      | nil => simp at hq
      | append_singleton m e =>
        cases e
        · exact ⟨m,rfl⟩
        · exact (MinimalLine.last (w := false::m) h).elim
    · exact h.first.elim

def lengthCap (q : ℕ) := q + (q-1)*(q^2/3 - q + 2)

theorem MinimalLine.gap_sum (h : MinimalLine w) (hq : 2 ≤ w.count false)
    (hp : link w = phase w a * disc) :
    w.length ≤ w.count false + (w.count false - 1)*(a+2) := by
  obtain ⟨m,rfl⟩ := h.ends hq
  have hm := sum_all_runs m (fun _ => a+2) 0 (by
    intro l n r he
    rw [he] at h hp
    simp only [List.append_assoc] at h hp
    exact MinimalLine.p_bound (l := false::l) (r := r++[false]) (n := n) (a := a) h hp)
  simp at hm ⊢
  omega

theorem MinimalLine.length_bound (h : MinimalLine w) (hq : 2 ≤ w.count false) :
    w.length ≤ lengthCap (w.count false) := by
  obtain ⟨i,hi⟩ := (carries_iff_phase _).mp h.returns
  have := h.returns.phase_bound hi
  exact (h.gap_sum hq hi).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end
end Burau4.Compass.OpenSlot
