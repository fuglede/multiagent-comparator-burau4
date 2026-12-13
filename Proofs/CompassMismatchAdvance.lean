import Proofs.CompassMismatchPair

/-! Each new descending letter preserves the absolute mismatch, whichever of the two signs it uses. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation
noncomputable section

variable {b : Bool} {r p q : Parity.Letter} {v w : Walk} {k h j a t : ℤ}

theorem Control.same (u : Control b p q w k h j a t)
    (d : height b (p::q::w)<height b (q::w)) (s : r.2=p.2)
    (f : height b (r::p::q::w)<height b (p::q::w)) :
    Control b r p (q::w) (1+Parity.orient b (disp r p)) (h-1) (j+1) a t := by
  have e : Mark (errorAt b r p (q::w)) (j+1) t := by
    rw [errorAt,straight_input s,u.straight_level d s f]
    exact u.other
  have l := (e.peak u.nz).le (drop_iff.mp f)
  rw [(u.drop d).2] at l
  refine ⟨u.keep (by omega),e,?_,u.ne,u.nz,u.different,u.opposite⟩
  rw [incoming,show changeDir r p=false by simp [changeDir,s,Crest.flip]]
  let i := Parity.orient b (disp r p)
  change Col.Cap (T (1+i)*(T (-i)*leadX b p (q::w))+_) _
  rw [shift_back]
  exact u.active.cap.mono (by omega)

theorem Control.turn (u : Control b p q w k h j a t)
    (red : FreeGroup.IsReduced (r::p::q::w))
    (d : height b (p::q::w)<height b (q::w)) (s : r.2≠p.2)
    (f : height b (r::p::q::w)<height b (p::q::w)) :
    Control b r p (q::w) (k-1+Parity.orient b (disp r p)) (h-1) (j+2) a (-t) := by
  have l := (u.drop d).2.trans (congrArg (· - 1) u.read.symm)
  obtain ⟨i,g⟩ := (switch_iff l red s (u.no_tie 3)).mp f
  have z := (u.err.peak u.nz).le g
  rw [u.read] at z
  refine ⟨u.keep (by omega),?_,?_,u.ne,neg_ne_zero.mpr u.nz,by have := u.opposite; omega,
    by have := u.different; omega⟩
  · rw [errorAt,(switch_data red s b).2,i]; exact u.active
  have e : changeDir r p=true := by
    cases t : r.2 <;> cases v : p.2 <;> simp [changeDir,Crest.flip,sign,t,v] at s ⊢
  rw [incoming,e]
  let m := Parity.orient b (disp r p)
  change Col.Cap (T (k-1+m)*(T (-m)*(Parity.side b (point p (q::w))).y)+_) _
  rw [shift_back]
  exact u.other.cap.mono (by omega)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
