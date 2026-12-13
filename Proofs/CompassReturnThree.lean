import Proofs.CompassReturnTwo

/-! A depth-three return must change sign and leaves only two possibilities for the coefficient difference. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch
noncomputable section

variable {b : Bool} {r p q : Parity.Letter} {v w : Walk} {k h j a t m n f : ℤ}

theorem Data.at_three (u : Data b p q w k h j a t m n f) (z : h-j=3) :
    Jet (observed b (p::q::w)) (h-1) a (m+t) := by
  have v := times_C u.err
  have g := (u.c.shift (-1)).add (Balance.pad v.mark (by omega))
  rw [show -1+h=h-1 by omega,add_zero,errorAt] at g
  rw [refresh_c,add_comm]
  exact g

theorem Data.at_three_x (u : Data b p q w k h j a t m n f) (z : h-j=3) :
    Jet (T 1*leadX b p (q::w)) (h-1) (-t + -a) (-n + -(m+t)) := by
  have v := u.active
  rw [show j+2=h-1 by omega] at v
  have g := v.add (negative (u.at_three z))
  rwa [add_neg_cancel_right] at g

theorem Data.three (u : Data b p q w k h j a t m n f)
    (red : FreeGroup.IsReduced (r::p::q::w)) (d : height b (p::q::w)<height b (q::w))
    (l : height b (r::p::q::w)<height b (p::q::w)) (z : h-j=3) :
    t= -a ∧ r.2≠p.2 ∧ (m+n=a ∨ m+n=2*a) := by
  have c := u.at_three z
  have x := u.at_three_x z
  have s : r.2≠p.2 := by
    intro g
    have e := (u.like d g l c.mark u.ne).2
    have m := drop_iff.mp l
    rw [straight_input g,show Parity.orient b (disp r p)=k-1 by omega,
      (measured _ _).unique (c.mark.peak u.ne)] at m
    have := (u.passive.mark.peak u.nz).le m
    omega
  have e : -t + -a=0 := by
    by_contra ng
    have := (against red s l c.mark u.ne x.mark ng).1
    have := u.nz; omega
  rw [e] at x
  refine ⟨by omega,s,?_⟩
  by_cases ng : -n + -(m+t)=0
  · omega
  have := (against red s l c.mark u.ne x.drop ng).1
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
