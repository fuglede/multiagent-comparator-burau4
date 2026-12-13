import Proofs.CompassNineSmall

/-! A seven-Q return has no internal stop at the origin modulo three.
The cost of twelve or more P steps then exceeds the available shift. -/
namespace Burau4.Compass.Nine
open Hex OpenSlot
noncomputable section

variable {w : List Bool} {a : ℕ}

theorem split_return (hr : MinimalLine w) (hs : 0 < rest w) :
    ∃ p s, path w = p++s ∧ origin p ∧ origin s ∧ p ≠ [] ∧ s ≠ [] := by
  obtain ⟨l,r,rfl,hz⟩ := rest_split hs
  obtain ⟨p,s,he,hp,ht,hl,hu⟩ := origin_split (l := l) (r := true::r)
    (by rw [state,hz]; rfl) (at_origin hr.returns)
  have hn : false ∈ l := by
    cases l with
    | nil => exact (MinimalLine.first (w := r) hr).elim
    | cons d l =>
      cases d
      · simp
      · exact (MinimalLine.first (w := l++true::r) hr).elim
  have hm : false ∈ r := by
    induction r using List.reverseRecOn with
    | nil => exact (MinimalLine.last (w := l) hr).elim
    | append_singleton r d =>
      cases d
      · simp
      · exact (MinimalLine.last (w := l++true::r) (by simpa using hr)).elim
  exact ⟨p,s,he,hp,ht,List.length_pos_iff.mp (hl.symm ▸ List.count_pos_iff.mpr hn),
    List.length_pos_iff.mp (by rw [hu]; exact List.count_pos_iff.mpr (by simp [hm]))⟩

theorem no_rest_seven (hr : MinimalLine w) (hq : w.count false = 7) : rest w = 0 := by
  by_contra! hh
  obtain ⟨p,s,he,hp,hs,hpn,hsn⟩ := split_return hr (Nat.pos_of_ne_zero hh)
  have ht := thin_seven hr hq
  have hl := path_length w
  rw [he] at ht hl
  rw [List.length_append,hq] at hl
  have hu (i : Fin 6) : h p i ≤ 2 ∧ h s i ≤ 2 := by
    have := ht i
    rw [h_append] at this
    unfold h at *
    omega
  by_cases hn : p.length ≤ 3
  · have hb := small_closed (fun i => (hu i).1) hp hn
    have := hr.simple hq (l := []) (r := s) he hb
    simp [hsn,hpn] at this
  · have hb := small_closed (fun i => (hu i).2) hs (by omega)
    have := hr.simple hq (l := p) (r := []) (by simpa using he) hb
    simp [hsn,hpn] at this

theorem q_lower (w : List Bool) : -(w.count false : ℤ) ≤ qSum w := by
  induction w with
  | nil => simp [qSum]
  | cons d w ih =>
    have he (i : I) : -1 ≤ qCost i := by fin_cases i <;> decide
    cases d <;> simp [qSum] <;> have := he (state w) <;> omega

theorem length_rest (hr : Carries w true) (hp : link w = phase w a * disc) :
    3*w.length ≤ 4*(a+w.count false) + 3*rest w := by
  have := cost_formula hr hp
  have := q_lower w
  have := counts w
  omega

theorem eight (hr : MinimalLine w) : 8 ≤ w.count false := by
  by_contra! ht
  have hq : w.count false = 7 := by have := hr.seven; omega
  obtain ⟨a,hp⟩ := (carries_iff_phase _).mp hr.returns
  have hh := length_rest hr.returns hp
  rw [no_rest_seven hr hq,(hr.at_seven hq hp).1,hq] at hh
  have := hr.nineteen
  omega

end
end Burau4.Compass.Nine
