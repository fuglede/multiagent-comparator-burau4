import Proofs.CompassIncidenceOrbit

/-! Normal forms ending at the scalar line. A second terminal cancellation occurs at exponent minus one. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


theorem turn_ne (i : ℤ) {p : Coord} (h : p ≠ 0) : turn i p ≠ 0 := by
  intro e
  apply h
  rw [← turn_left i p,e]
  simp [turn]

theorem mirror_ne {p : Coord} (h : p ≠ 0) : mirror p ≠ 0 := by
  intro e
  apply h
  rw [← mirror_twice p,e]
  simp [mirror]

theorem mirror_back {p : Coord} (h : onLine p) : onLine (mirror (turn (-1) p)) := by
  have he : T 1 * T (-1) = (1:R) := by rw [← T_add,add_neg_cancel,T_zero]
  have e : p.1 = -p.2 := eq_neg_of_add_eq_zero_left h
  simp only [onLine,turn,mirror,e,B,C',P,Sides.S,neg_zero,mul_one,T_zero,one_mul]
  linear_combination -p.2 * he

inductive Built : Coord → Prop
  | start {p : Coord} (hn : p ≠ 0) (h : onLine p) : Built p
  | step {p : Coord} (b : Built p) (i : ℤ) (hi : i ≠ 0)
      (hs : i ≠ -1 ∨ ¬ onLine p) : Built (mirror (turn i p))

theorem Built.nz {p : Coord} (b : Built p) : p ≠ 0 := by
  induction b with
  | start h _ => exact h
  | step _ i _ _ ih => exact mirror_ne (turn_ne i ih)

theorem Built.reach {p : Coord} (b : Built p) : Reach p := by
  induction b with
  | start _ h => exact .start h
  | step _ i _ _ ih => exact (ih.move i).flip

def Normal (p : Coord) := ∃ i q, Built q ∧ p = turn i q

theorem Built.normal {p : Coord} (b : Built p) : Normal p := ⟨0,p,b,(turn_zero _).symm⟩

theorem Normal.flip {p : Coord} (h : Normal p) : Normal (mirror p) := by
  obtain ⟨i,q,b,rfl⟩ := h
  by_cases hi : i=0
  · rw [hi,turn_zero]
    cases b with
    | start hn h =>
      have he : onLine (turn 1 (mirror q)) := on_mirror (by rwa [mirror_twice])
      exact ⟨-1,_,.start (turn_ne 1 (mirror_ne hn)) he,(turn_left 1 _).symm⟩
    | @step p c j _ _ => rw [mirror_twice]; exact ⟨j,p,c,rfl⟩
  by_cases he : i ≠ -1 ∨ ¬ onLine q
  · exact (b.step i hi he).normal
  push Not at he
  rw [he.1]
  exact (Built.start (mirror_ne (turn_ne _ b.nz)) (mirror_back he.2)).normal

theorem Reach.normal {p : Coord} (h : Reach p) (hn : p ≠ 0) : Normal p := by
  induction h with
  | start h => exact (Built.start hn h).normal
  | @move p i _ ih =>
    obtain ⟨j,q,b,rfl⟩ := ih (by rintro rfl; simp [turn] at hn)
    exact ⟨i+j,q,b,turn_turn _ _ _⟩
  | flip _ ih => exact (ih (by rintro rfl; simp [mirror] at hn)).flip

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
