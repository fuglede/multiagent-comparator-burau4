import Proofs.CompassSixArea

/-! The sign count leaves only a single idle gap of length seven.
It would repeat a direction, contradicting equality in the area bound. -/
namespace Burau4.Compass.OpenSlot
noncomputable section

private theorem repeats (l r : List Bool) :
    ∃ i, 2 ≤ hist (l ++ false :: (List.replicate 7 true ++ false :: r)) i := by
  induction l with
  | nil =>
    refine ⟨0,?_⟩
    simp [List.replicate_succ,hist,show (0 : Fin 6)-1 = 5 by decide]
  | cons d l ih =>
    obtain ⟨i,hi⟩ := ih
    cases d
    · exact ⟨i-1,by rw [List.cons_append,hist,sub_add_cancel]; omega⟩
    · exact ⟨i+1,by rwa [List.cons_append,hist,add_sub_cancel_right]⟩

private theorem gap {w : List Bool} (h : MinimalLine w)
    (hb : BoundedIdle w 7) (hd : ∀ i, hist w i = 1) : BoundedIdle w 6 := by
  intro l n r hw hs
  have hn := hb l n r hw hs
  by_contra! hh
  have : n = 7 := by omega
  subst n
  subst w
  induction l using List.reverseRecOn with
  | nil => exact (MinimalLine.first (w := List.replicate 6 true ++ r) h).elim
  | append_singleton l d =>
    cases d
    · cases r with
      | nil =>
        have he : run (l++[false]) true 7 [] = ((l++[false]) ++ List.replicate 6 true) ++ [true] := by
          simp [run,List.replicate_succ']
        rw [he] at h
        exact h.last
      | cons e r =>
        cases e
        · obtain ⟨i,hi⟩ := repeats l r
          simp only [run,List.append_assoc,List.cons_append,List.nil_append] at hd
          rw [hd] at hi
          omega
        · have ht : state r = .A := by cases he : state r <;> simp [state,he,State.move] at hs ⊢
          have := hb (l++[false]) 8 r (by simp [run,List.replicate_succ']) ht
          omega
    · have := hb l 8 r (by simp [run,List.replicate_succ]) hs
      omega

theorem MinimalLine.seven {w : List Bool} (h : MinimalLine w) : 7 ≤ w.count false := by
  by_contra! ht
  have hq : w.count false = 6 := by have := h.six; omega
  obtain ⟨a,hp⟩ := (carries_iff_phase _).mp h.returns
  have hu := h.returns.phase_bound hp
  have hv := h.returns.shift_mod hp
  rw [hq] at hu hv
  norm_num at hu hv
  have hl := h.nineteen
  have ha : a = 2 ∨ a = 6 := by omega
  rcases ha with rfl|rfl
  · have := h.budget_length hp (h.limit hp)
    rw [hq] at this
    norm_num at this
    omega
  have hb := gap h (h.limit hp) (h.returns.distinct hp hq)
  obtain ⟨hs,he⟩ := h.returns.signs hp
  have hi := h.budget hs hb
  have hf := active_exact w
  have hg := q_balance w
  rw [hs,he,State.credit] at hf
  have := counts w
  omega

end
end Burau4.Compass.OpenSlot
