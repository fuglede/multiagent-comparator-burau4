import Proofs.CompassHexWedge

/-! The area deficit bounds the positive orientation of every ordered
triple of vertices. Equality forces all triples to have clockwise or flat turns. -/
namespace Burau4.Compass.OpenSlot
noncomputable section

def blockTest (w : List Bool) (a : ℕ) :=
  ∀ l u v r : Hex.Path, Hex.path w = l++(u++v)++r →
    6*((a : ℤ) + w.count false) + spread w + 6*imbalance w ^ 2 + 24*Hex.wedge u v ≤
      2*(w.count false : ℤ)^2

variable {w : List Bool} {a : ℕ}

theorem Carries.block_area (h : Carries w true) (hp : link w = phase w a * disc) :
    blockTest w a := by
  intro l u v r hw
  have hs := Hex.wedge_bound h.balanced hw
  simp only [Hex.score,Hex.h_hist,Hex.bad_path] at hs
  have hh := (misses_spec w).1
  have he := deficit_eq w
  unfold deficit at he
  dsimp only at he
  rw [link_phase_index hp] at he
  unfold spread imbalance at *
  rw [hist_misses] at hh he ⊢
  dsimp only at hh he ⊢
  rw [← hh] at he ⊢
  linarith only [hs,he]

theorem MinimalLine.clockwise (h : MinimalLine w) (hq : w.count false = 7)
    {l u v r : Hex.Path} (hw : Hex.path w = l++(u++v)++r) : Hex.wedge u v ≤ 0 := by
  obtain ⟨a,hp⟩ := (carries_iff_phase _).mp h.returns
  obtain ⟨rfl,hs,ht,_⟩ := h.at_seven hq hp
  have he := h.returns.block_area hp l u v r hw
  rw [hq,hs,ht] at he
  norm_num at he
  omega

end
end Burau4.Compass.OpenSlot
