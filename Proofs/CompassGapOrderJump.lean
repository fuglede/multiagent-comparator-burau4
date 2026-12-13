import Proofs.CompassGapOrderArithmetic

/-! All strictly rising extensions of a unit run pass the gap scan, including jumps of arbitrary size. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.GapOrder
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise
noncomputable section

variable {b : Bool} {v w : Walk} {p q : Parity.Letter} {t : Leading.Track}

theorem steady.move (f : steady t) (n : (t.next b p q).c.a≠0) :
    let r := t.next b p q
    allowed b p q t r=true ∧ (r.c.h=t.c.h+1 → steady r) := by
  let k := Parity.orient b (disp p q)
  let y := if changeDir p q then t.x else t.y
  by_cases z : y.a=0 ∨ k+y.h<t.c.h
  · have g := f.low b p q z
    exact ⟨g.1,fun _ => g.2.1⟩
  have g : (y.move k).a= -1 := by
    change y.a= -1
    have e : y.a=0 ∨ y.a= -1 := by
      unfold y; split
      · simp [Leading.Track.x,f.1]
      exact f.2.imp_right And.left
    exact e.resolve_left (not_or.mp z).1
  have l : t.c.h<(y.move k).h := by
    have a : t.c.h≠(y.move k).h := fun d => n (no_equal f.1 g d)
    change t.c.h<k+y.h
    change t.c.h≠k+y.h at a
    omega
  obtain ⟨e,a⟩ := jump_case f.1 g l
  have u : (t.next b p q).y.a= -1 ∨ (t.next b p q).y.a=0 := by
    simp only [Leading.Track.next,Leading.Track.update,Leading.Two.move]
    split
    · have := f.2; omega
    simp [Leading.Track.x,f.1]
  change (t.next b p q).c.a= -1 at a
  change (t.next b p q).c.h=_ at e
  exact ⟨decide_eq_true ⟨n,.inl (by omega)⟩,fun h => by omega⟩

theorem steady_scan (u : uniform b (q::w)) :
    ∃ t, scan b q w=some t ∧ steady t := by
  induction w generalizing q with
  | nil => exact ⟨_,rfl,by simp [steady,Leading.first]⟩
  | cons p w ih =>
    obtain ⟨r,h,f⟩ := ih u.tail
    have a := (scan_sound h).1
    have n := (a.moves q).1.mpr u.higher
    obtain ⟨e,t⟩ := f.move n
    have z := u [] q (p::w) rfl
    rw [((a.moves q).2 n).height_eq,a.height_eq] at z
    exact ⟨_,by simp [scan,h,e],t z⟩

theorem jump_passes (u : uniform b w) (a : succeeds b (p::w)=true) :
    check b (p::w)=true := by
  cases w with
  | nil => rfl
  | cons q w =>
    obtain ⟨t,h,f⟩ := steady_scan u
    have n := ((scan_sound h).1.moves p).1.mpr (rises a)
    simp [check,scan,h,(f.move n).1]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.GapOrder
