import Proofs.CompassMismatchControl

/-! Both updated errors have precisely determined leading coefficients, even when the observation has a tie. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation
noncomputable section

variable {b : Bool} {r p q : Parity.Letter} {v w : Walk} {k h j a t : ℤ}

theorem Control.active (u : Control b p q w k h j a t) :
    Mark (T 1*leadX b p (q::w)+observed b (p::q::w)) (j+2) (-t) := by
  rw [new_error,add_comm j 2]
  have z := u.err.shift 2
  exact ⟨z.cap.neg,by rw [← z.coeff]; simp⟩

theorem Control.other (u : Control b p q w k h j a t) :
    Mark (T (k-1)*(Parity.side b (point p (q::w))).y+observed b (p::q::w)) (j+1) t := by
  have g : (Parity.side b (point p (q::w))).y=(incoming b p q w).x := by
    rw [← incoming_step]; rfl
  have l : Mark (C' 0*errorAt b p q w) (j+1) t := by
    simp only [C',neg_zero,T_zero,mul_one,add_mul,one_mul]
    rw [add_comm,add_comm j 1]
    exact smaller (u.err.shift 1) u.err.cap (by omega)
  have f := smaller l (u.passive.shift (-1)) (by omega)
  rw [mul_add (T (-1)),← mul_assoc,← T_add,show -1+k=k-1 by omega,errorAt] at f
  rw [g,refresh_c,add_left_comm]
  exact f

theorem Control.straight_level (u : Control b p q w k h j a t)
    (d : height b (p::q::w)<height b (q::w)) (s : r.2=p.2)
    (f : height b (r::p::q::w)<height b (p::q::w)) :
    Parity.orient b (disp r p)=k-1 := by
  have z := (Descent.delayed f.le).1
  rw [straight_input s,← incoming_step,(u.drop d).2] at z
  have l := peak_cancel (peak_T _) (u.copied d) (show k+(h-k)=h by omega)
  have g : (Col.step (incoming b p q w)).y=(incoming b p q w).x := rfl
  rw [g] at z
  have := z.unique (l.shift (Parity.orient b (disp r p)))
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
