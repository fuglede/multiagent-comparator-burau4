import Proofs.CompassDepthBoundary

/-! A descending step whose two competing leading coefficients have different absolute values. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation
noncomputable section

structure Control (b : Bool) (p q : Parity.Letter) (w : Walk) (k h j a t : ℤ) : Prop where
  c : Mark (observed b (q::w)) h a
  err : Mark (errorAt b p q w) j t
  passive : Col.Cap (T k*(incoming b p q w).x+observed b (q::w)) (j+1)
  ne : a≠0
  nz : t≠0
  different : t≠a
  opposite : t≠ -a

variable {b : Bool} {r p q : Parity.Letter} {v w : Walk} {k h j a t : ℤ}

theorem separated {f g : R} {n : ℤ} (e : Mark f j t) (u : Mark g h a)
    (s : t≠0) (m : a≠0) (l : t≠ -a) : Col.Peak (T n*f+g) (max (n+j) h) := by
  rcases lt_trichotomy (n+j) h with z|z|z
  · rw [max_eq_right z.le]
    exact (u.peak m).after (e.shift n).cap z
  · have d := e.shift n
    rw [z] at d
    rw [z,max_self]; exact (d.add u).peak (by omega)
  rw [max_eq_left z.le]
  exact ((e.shift n).peak s).add u.cap z

theorem Control.read (u : Control b p q w k h j a t) : height b (q::w)=h :=
  (measured _ _).unique (u.c.peak u.ne)

theorem Control.no_tie (u : Control b p q w k h j a t) (n : ℤ) :
    ¬oppositeAt b p q w n := by
  intro e
  have g := (separated u.err u.c u.nz u.ne u.opposite).le e
  rw [u.read] at g; omega

theorem Control.drop (u : Control b p q w k h j a t)
    (d : height b (p::q::w)<height b (q::w)) :
    j+2≤h ∧ height b (p::q::w)=h-1 := by
  have t := mt (deep_iff d).mp (u.no_tie 2)
  have f := (u.err.peak u.nz).le (drop_iff.mp d)
  rw [u.read] at d t f; omega

theorem Control.keep (u : Control b p q w k h j a t) (l : j+3 ≤ h) :
    Mark (observed b (p::q::w)) (h-1) a := by
  have z : Col.Peak (C' 0) 1 := ends_reflection.2.2.1.hi
  rw [refresh_c,add_comm,show h-1= -1+h by omega]
  exact smaller (u.c.shift (-1)) (z.cap.mul u.err.cap) (by omega)



theorem Control.copied (u : Control b p q w k h j a t)
    (d : height b (p::q::w)<height b (q::w)) :
    Col.Peak (T k*(incoming b p q w).x) h := by
  have z := (u.c.peak u.ne).neg.after u.passive (by have := (u.drop d).1; omega)
  rwa [add_neg_cancel_right] at z

open Gate

theorem Control.no_end (u : Control b p q w k h j a t)
    (d : height b (p::q::w)<height b (q::w)) :
    output (Y (p::q::w))≠output (Y []) := by
  intro e
  rw [show Y []=1 from map_one exchange] at e
  have z : point p (q::w)=origin := by
    rw [point,col_change p.1 p.1 (sign p.2) (sign p.2) e]
    simp [Crest.flip,power,pivot,frontCol,look,tailCol,axis_matrix,diagonalStep,origin,
      Col.swap,Col.change,exchange_b]
  have g : (incoming b p q w).x=0 := by
    change (Col.step (incoming b p q w)).y=0
    rw [incoming_step,z]
    exact (start_side b).2.1
  exact (u.copied d).ne (by rw [g,mul_zero])
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
