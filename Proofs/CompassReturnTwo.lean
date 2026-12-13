import Proofs.CompassReturnNext

/-! At depth two the leading terms must cancel. Only three values of the next coefficient are possible. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch
noncomputable section

variable {b : Bool} {r p q : Parity.Letter} {v w : Walk} {k h j a t m n f : ℤ}

theorem Data.at_two (u : Data b p q w k h j a t m n f) (z : h-j=2) :
    Jet (observed b (p::q::w)) (h-1) (a+t) (m+(n+t)) := by
  have v := times_C u.err
  have c := u.c.shift (-1)
  rw [show -1+h=h-1 by omega] at c
  rw [show j+1=h-1 by omega,errorAt] at v
  rw [refresh_c,add_comm]
  exact c.add v

theorem Data.at_two_x (u : Data b p q w k h j a t m n f) (z : h-j=2) :
    Mark (T 1*leadX b p (q::w)) h (-t) := by
  have g : Mark (-(observed b (p::q::w))) (h-1) _ := (negative (u.at_two z)).mark
  have e := smaller u.active.mark g.cap (by omega)
  rw [add_neg_cancel_right,show j+2=h by omega] at e
  exact e

theorem Data.two (u : Data b p q w k h j a t m n f)
    (red : FreeGroup.IsReduced (r::p::q::w)) (d : height b (p::q::w)<height b (q::w))
    (l : height b (r::p::q::w)<height b (p::q::w)) (z : h-j=2) :
    t= -a ∧ (m+n=0 ∨ m+n=a ∨ m+n=2*a) := by
  have c := u.at_two z
  have x := u.at_two_x z
  have e : a+t=0 := by
    by_contra ng
    by_cases s : r.2=p.2
    · have := (u.like d s l c.mark ng).1
      have := u.nz; omega
    have := (against red s l c.mark ng x (neg_ne_zero.mpr u.nz)).2
    have := (switch_data red s b).1; omega
  rw [e] at c
  refine ⟨by omega,?_⟩
  by_cases ng : m+(n+t)=0
  · omega
  by_cases s : r.2=p.2
  · have := (u.like d s l c.drop ng).1; omega
  have := (against red s l c.drop ng x (neg_ne_zero.mpr u.nz)).1
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
