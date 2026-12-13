import Proofs.CompassContinuationValley

/-! A positive branch cannot terminate at the origin. Any further step of the same sign is forced. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder
noncomputable section

variable {b : Bool} {r p q : Parity.Letter} {w : Walk} {k h j : ℤ}

theorem Ray.drop (a : Ray b p q w k h j)
    (d : height b (p::q::w)<height b (q::w)) :
    j+2 ≤ h ∧ height b (p::q::w)=h-1 := by
  have t := (measured _ _).unique a.update.peak
  rw [a.read] at d
  omega

theorem Ray.copy (a : Ray b p q w k h j)
    (d : height b (p::q::w)<height b (q::w)) (u : r.2=p.2)
    (f : height b (r::p::q::w)<height b (p::q::w)) :
    Ray b r p (q::w) 1 (h-1) (j+1) := by
  obtain ⟨le,t⟩ := a.drop d
  have x := a.c.peak.neg.after a.x (by omega)
  rw [add_neg_cancel_right] at x
  have y := peak_cancel (peak_T _) x (show k+(h-k)=h by omega)
  have z := (Descent.delayed f.le).1
  rw [copied u a.same,t] at z
  have e := z.unique (y.shift (Parity.orient b (bend r p q)))
  have l := a.next (r:=r) u (by omega)
  rwa [max_eq_right (by omega : j+1≤h-1)] at l

theorem Ray.switch (a : Ray b p q w k h j)
    (red : FreeGroup.IsReduced (r::p::q::w))
    (d : height b (p::q::w)<height b (q::w)) (u : r.2≠p.2)
    (f : height b (r::p::q::w)<height b (p::q::w)) :
    Parity.orient b (disp r p)=1 ∧ j+5≤h := by
  have t := (a.drop d).2.trans (congrArg (· - 1) a.read.symm)
  obtain ⟨l,g⟩ := (switch_iff t red u (no_opposite (by rw [a.read]; exact a.c) a.e)).mp f
  have z := a.e.peak.le g
  rw [a.read] at z
  exact ⟨l,by omega⟩

open Gate

theorem Ray.no_end (a : Ray b p q w k h j) :
    output (Y (p::q::w)) ≠ output (Y []) := by
  intro e
  rw [show Y []=1 from map_one exchange] at e
  have z : point p (q::w)=origin := by
    rw [point,col_change p.1 p.1 (sign p.2) (sign p.2) e]
    simp [Crest.flip,power,pivot,frontCol,look,tailCol,axis_matrix,diagonalStep,origin,
      Col.swap,Col.change,exchange_b]
  have v : leadX b p (q::w)=0 := by rw [leadX,z]; exact (start_side b).1
  have u := new_error b p q w
  rw [v,mul_zero,zero_add] at u
  exact (a.update.add (a.e.shift 2)).peak.ne (by rw [u,neg_add_cancel])

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
