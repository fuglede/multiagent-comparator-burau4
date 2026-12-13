import Proofs.CompassDescentBend

/-! A one-step passage between opposite climbs forces a third coefficient to cancel. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

variable {b : Bool} {r p q : Parity.Letter} {w : Walk}

theorem refresh_c (b : Bool) (p q : Parity.Letter) (w : Walk) :
    observed b (p::q::w) =
      C' 0 * ((incoming b p q w).y+observed b (q::w)) + T (-1)*observed b (q::w) := by
  have g : (Col.step (incoming b p q w)).c=previous (incoming b p q w).swap := rfl
  rw [incoming_step,← c_point,previous_eq] at g
  simpa only [Col.swap,incoming_c] using g

theorem Bridge.remainder (a : Bridge r p q w)
    (h : height b (p::q::w)<height b (q::w)) :
    Col.Cap (observed b (p::q::w) - T (-1)*observed b (q::w)) (height b (q::w)-2) := by
  have f := (exposed (a.up b)).2.shift (-1)
  have g := (Descent.delayed (a.fall b)).2
  rw [copied a.like.1 a.like.2,a.minus h,a.shift b,a.minus h] at g
  have e := g.add f.neg (j:=height b (q::w)-2) (by omega) (by omega)
  rw [mul_add,show ∀ x y z : R, x+y+ -(x+z)=y-z by intros; ring] at e
  exact e

theorem Bridge.third (a : Bridge r p q w)
    (h : height b (p::q::w)<height b (q::w)) :
    Col.Cap ((incoming b p q w).y+observed b (q::w)) (height b (q::w)-3) := by
  have t := a.remainder h
  rw [refresh_c,add_sub_cancel_right] at t
  by_cases z : (incoming b p q w).y+observed b (q::w)=0
  · rw [z]; exact cap_zero _
  obtain ⟨i,j,e,_⟩ := finite_ends z
  have g : Col.Peak ((incoming b p q w).y+observed b (q::w)) i := e.hi
  have f : Col.Peak (C' 0) 1 := ends_reflection.2.2.1.hi
  have := (f.mul g).le t
  exact g.cap.mono (by omega)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
