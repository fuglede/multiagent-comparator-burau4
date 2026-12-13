import Proofs.CompassParityUnits

/-! Predict leading coefficients at one end until a sum actually vanishes. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

structure Term where
  height : ℤ
  coeff : ℤ
  deriving DecidableEq, Repr

def Term.shift (k : ℤ) (t : Term) : Term := ⟨k+t.height,t.coeff⟩

def Term.tracks (t : Term) (f : R) :=
  if t.coeff=0 then f=0 else Mark f t.height t.coeff

def combine (c y : Term) : Term :=
  if y.coeff=0 ∨ y.height<c.height then ⟨c.height+1,c.coeff⟩
  else if c.height<y.height then ⟨y.height+1,y.coeff⟩
  else ⟨c.height+1,c.coeff+y.coeff⟩

variable {v : Col} {f : R} {c y : Term}

theorem Term.tracks_shift (k : ℤ) (t : y.tracks f) : (y.shift k).tracks (T k*f) := by
  change if y.coeff=0 then T k*f=0 else Mark (T k*f) (k+y.height) y.coeff
  unfold tracks at t
  split at t
  next h => rw [ite_eq_left h,t,mul_zero]
  next h => rw [ite_eq_right h]; exact t.shift k

theorem Term.tracks_mark (a : Mark f y.height y.coeff) (n : y.coeff≠0) : y.tracks f := by
  rw [tracks,ite_eq_right n]; exact a

theorem combine_sound (z : Mark v.c c.height c.coeff) (n : c.coeff≠0)
    (u : y.tracks v.y) (a : (combine c y).coeff ≠ 0) :
    Face (Col.step v) (combine c y).height (combine c y).coeff := by
  unfold combine at *
  unfold Term.tracks at u
  split
  next e =>
    apply Crest.lower _ z n
    split at u
    · rw [u]; exact cap_zero _
    · exact u.cap.mono (by omega)
  next e =>
    rw [ite_eq_right (by tauto : y.coeff≠0)] at u
    split
    next t => exact higher u z (by tauto) t
    next t =>
      have h : y.height=c.height := by omega
      rw [h] at u
      rw [ite_eq_right e,ite_eq_right t] at a
      exact face u z a

theorem combine_height (c y : Term) : c.height < (combine c y).height := by
  unfold combine; split_ifs <;> simp; omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
