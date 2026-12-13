import Proofs.CompassSwitches

/-! The three incidence counts are complementary to the skipped
translations. At the smallest possible minority the spread is forced. -/
namespace Burau4.Compass
noncomputable section

theorem touches_misses (w : List Bool) :
    let (x,y,z) := misses w
    let q := (w.count false : ℤ)
    touches (some true) w + x = q ∧ touches none w + y = q ∧
      touches (some false) w + z = q := by
  induction w with
  | nil => simp [misses,touches]
  | cons d w ih =>
    rw [misses]
    generalize misses w = v at *
    obtain ⟨x,y,z⟩ := v
    dsimp only at ih
    cases d <;> simp [touches,next,incident] <;> omega

theorem Square.miss_limits {w : List Bool} (h : Square w) (ho : w.length % 2 = 1) :
    let (x,y,z) := misses w
    let q := (w.count false : ℤ)
    x + 5 + 2*losses (some true) w ≤ q ∧ y + 5 + 2*losses none w ≤ q ∧
      z + 5 + 2*losses (some false) w ≤ q := by
  have hh := touches_misses w
  have := h.incidence ho (some true)
  have := h.incidence ho none
  have := h.incidence ho (some false)
  generalize misses w = v at *
  obtain ⟨x,y,z⟩ := v
  dsimp only at hh ⊢
  omega

theorem Square.eight_distribution {w : List Bool} (h : Square w) (ho : w.length % 2 = 1)
    (hq : w.count false = 8) :
    misses w = (2,3,3) ∨ misses w = (3,2,3) ∨ misses w = (3,3,2) := by
  have he := h.miss_limits ho
  have hm := (misses_spec w).1
  generalize misses w = v at *
  obtain ⟨x,y,z⟩ := v
  simp only [Prod.mk.injEq] at he hm ⊢
  omega

theorem Square.eight_length {w : List Bool} (h : Square w) (ho : w.length % 2 = 1)
    (hq : w.count false = 8) : w.length + 6*badPairs w = 55 := by
  have hd : spread w = 2 := by
    rcases h.eight_distribution ho hq with he|he|he <;> norm_num [spread,he]
  have he := h.pair_identity
  rw [hd,hq] at he
  omega

end
end Burau4.Compass
