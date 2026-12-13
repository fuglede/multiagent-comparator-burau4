import Proofs.CompassMismatchCriterion

/-! The first two coefficients of the two error polynomials during a descending stretch. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch
noncomputable section

structure Data (b : Bool) (p q : Parity.Letter) (w : Walk) (k h j a t m n f : ℤ) : Prop where
  c : Jet (observed b (q::w)) h a m
  err : Jet (errorAt b p q w) j t n
  other : Mark (T k*(incoming b p q w).x+observed b (q::w)) (j+1) f
  ne : a≠0
  nz : t≠0

variable {b : Bool} {r p q : Parity.Letter} {v w : Walk} {k h j a t m n f : ℤ}

theorem negative {x : R} (e : Jet x j t n) : Jet (-x) j (-t) (-n) :=
  ⟨⟨e.mark.cap.neg,by rw [← e.mark.coeff]; simp⟩,by rw [← e.next]; simp⟩

theorem times_C {x : R} (e : Jet x j t n) : Jet (C' 0*x) (j+1) t (n+t) := by
  simp only [C',neg_zero,T_zero,mul_one,add_mul,one_mul]
  have z := (e.shift 1).add (Balance.pad e.mark (by omega))
  rw [add_zero,add_comm 1 j] at z
  rw [add_comm]
  exact z

theorem Data.height_eq (u : Data b p q w k h j a t m n f) : height b (q::w)=h :=
  (measured _ _).unique (u.c.mark.peak u.ne)

theorem Data.bound (u : Data b p q w k h j a t m n f)
    (d : height b (p::q::w)<height b (q::w)) : j+2≤h := by
  have g := (u.err.mark.peak u.nz).le (drop_iff.mp d)
  rw [u.height_eq] at g
  omega

theorem Data.active (u : Data b p q w k h j a t m n f) :
    Jet (T 1*leadX b p (q::w)+observed b (p::q::w)) (j+2) (-t) (-n) := by
  rw [new_error,add_comm j 2]
  exact negative (u.err.shift 2)

theorem Data.passive (u : Data b p q w k h j a t m n f) :
    Jet (T (k-1)*(Parity.side b (point p (q::w))).y+observed b (p::q::w)) (j+1) t (n+t+f) := by
  have g : (Parity.side b (point p (q::w))).y=(incoming b p q w).x := by
    rw [← incoming_step]; rfl
  have l := (times_C u.err).add (Balance.pad (u.other.shift (-1)) (by omega))
  rw [add_zero,mul_add (T (-1)),← mul_assoc,← T_add,show -1+k=k-1 by omega,errorAt] at l
  rw [g,refresh_c,add_left_comm]
  exact l

theorem Data.stable (u : Data b p q w k h j a t m n f) (l : 4≤h-j) :
    Jet (observed b (p::q::w)) (h-1) a m := by
  have v := times_C u.err
  have z := (u.c.shift (-1)).add (under (v.mark.cap.mono (by omega)))
  rw [add_zero,add_zero,show -1+h=h-1 by omega,errorAt] at z
  rw [refresh_c,add_comm]
  exact z

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
