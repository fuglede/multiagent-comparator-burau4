import Proofs.CompassIncidenceWidth

/-! A forced shift followed by reflection removes one layer of the orbit. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


def align (p : Coord) := turn (-offset p) p
def peel (p : Coord) := mirror (align p)

theorem Reach.shape {p : Coord} (h : Reach p) (hn : p ≠ 0) :
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ (width p.1 = width p.2 + 1 ∨ onLine (align p)) := by
  obtain ⟨i,q,b,rfl⟩ := h.normal hn
  obtain ⟨j,l,d,a,e⟩ := built_ends b
  obtain ⟨ho,hu,hv,hw⟩ := measure_turn a i
  refine ⟨hv,hw,?_⟩
  rcases e with e|⟨_,e⟩
  · exact .inl (by omega)
  · exact .inr (by rwa [align,ho,turn_left])

theorem reach_peel (p : Coord) : Reach (peel p) ↔ Reach p := by
  rw [peel,reach_mirror,align,reach_turn]

theorem Reach.decreases {p : Coord} (h : Reach p) (he : ¬ onLine (align p)) :
    mass (peel p) + 3 ≤ mass p := by
  have hn : p ≠ 0 := by
    rintro rfl
    simp [onLine,align,turn] at he
  obtain ⟨i,q,b,rfl⟩ := h.normal hn
  obtain ⟨j,l,d,a,_⟩ := built_ends b
  have ho : align (turn i q) = q := by rw [align,(measure_turn a i).1,turn_left]
  rw [ho] at he
  rw [peel,ho]
  change mass (mirror q) + 3 ≤ mass q
  cases b with
  | start _ hq => contradiction
  | step b k hk hs =>
    rw [mirror_twice]
    exact b.grow hk hs

theorem reach_align (p : Coord) (h : onLine (align p)) : Reach p :=
  (reach_turn _ _).mp (.start h)

theorem on_zero : onLine (align 0) := by simp [onLine,align,turn]

def check : ℕ → Coord → Prop
  | 0, p => onLine (align p)
  | n+1, p => onLine (align p) ∨ (mass (peel p) + 3 ≤ mass p ∧ check n (peel p))

theorem check_iff (n : ℕ) (p : Coord) (hm : mass p / 3 ≤ n) :
    check n p ↔ Reach p := by
  induction n generalizing p with
  | zero =>
    rw [check]
    exact ⟨reach_align p,fun h => by by_contra he; have := h.decreases he; omega⟩
  | succ n ih =>
    rw [check]
    constructor
    · rintro (h|⟨e,h⟩)
      · exact reach_align _ h
      · exact (reach_peel _).mp ((ih _ (by omega)).mp h)
    · intro h
      by_cases he : onLine (align p)
      · exact .inl he
      have hh := h.decreases he
      exact .inr ⟨hh,(ih _ (by omega)).mpr ((reach_peel _).mpr h)⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
