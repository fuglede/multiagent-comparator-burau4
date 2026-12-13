import Proofs.CompassHexArea

/-! A repeated vertex of the path costs area on both sides.
At seven Q steps there is no nonempty proper closed subpath. -/
namespace Burau4.Compass.OpenSlot
noncomputable section

variable {w : List Bool} {a : ℕ}

theorem shift_area (w : List Bool) :
    moment w - 1 + w.count false = 2*Hex.area (Hex.path w) := by
  have he := deficit_eq w
  unfold deficit spread at he
  have hh := (misses_spec w).1
  rw [hist_misses] at he hh
  dsimp only at he hh
  simp only [Hex.area,Hex.h_hist,Hex.bad_path]
  rw [← hh] at he ⊢
  linarith only [he]

theorem path_length (w : List Bool) : (Hex.path w).length = w.count false := by
  induction w with
  | nil => rfl
  | cons d w ih => cases d <;> simp [Hex.path,ih]

def pieceTest (w : List Bool) (a : ℕ) :=
  ∀ l s r : Hex.Path, Hex.path w = l++s++r → Hex.Balanced s →
    3*((a : ℤ)+w.count false) ≤ (s.length : ℤ)^2 + ((l.length : ℤ)+r.length)^2

theorem Carries.pieces (h : Carries w true) (hp : link w = phase w a * disc) : pieceTest w a := by
  intro l s r hw hs
  have hb := h.balanced
  have ha := shift_area w
  rw [hw] at hb
  obtain ⟨hl,he⟩ := Hex.split_closed hb hs
  rw [hw,he,link_phase_index hp] at ha
  have hr := Hex.area_bound hl
  rw [List.length_append,Nat.cast_add] at hr
  linarith only [ha,hr,Hex.area_bound hs]

theorem MinimalLine.simple (h : MinimalLine w) (hq : w.count false = 7)
    {l s r : Hex.Path} (hw : Hex.path w = l++s++r) (hs : Hex.Balanced s) :
    s = [] ∨ l = [] ∧ r = [] := by
  obtain ⟨a,hp⟩ := (carries_iff_phase _).mp h.returns
  have he := h.returns.pieces hp l s r hw hs
  have hh := path_length w
  rw [hw,hq,List.length_append,List.length_append] at hh
  rw [(h.at_seven hq hp).1,hq] at he
  by_contra! hn
  have hx : 1 ≤ s.length := List.length_pos_iff.mpr hn.1
  have hy : 1 ≤ l.length + r.length := by
    by_contra! hz
    exact hn.2 (List.length_eq_zero_iff.mp (by omega)) (List.length_eq_zero_iff.mp (by omega))
  rw [show (l.length : ℤ)+r.length = 7-s.length by omega] at he
  have : s.length ≤ 6 := by omega
  have ht := mul_nonneg (show 0 ≤ (s.length : ℤ)-1 by omega) (show 0 ≤ 6-(s.length : ℤ) by omega)
  norm_num at he
  linarith only [ht,he]

end
end Burau4.Compass.OpenSlot
