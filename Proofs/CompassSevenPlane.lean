import Proofs.CompassSevenLine

/-! Second moments force three constraints on the positions of the indices. -/
namespace Burau4.Compass.Seven
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


theorem left_delta (r a b c d e k : ℤ) :
    square (r+k) (a-3*k) (b+3*k) (c-2*k) (d+3*k) (e-3*k) - square r a b c d e =
      -14*k*(-3*r-4*a+b+4*c+2*d+5*k) := by
  unfold square
  ring

theorem right_delta (a b c d e f k : ℤ) :
    square (a-3*k) (b+3*k) (c-2*k) (d+3*k) (e-3*k) (f+k) - square a b c d e f =
      -14*k*(2*b+4*c+d-4*e-3*f+5*k) := by
  unfold square
  ring

theorem core_delta (a b c d e k : ℤ) :
    inner (a-3*k) (b+3*k) (c-2*k) (d+3*k) (e-3*k) - inner a b c d e =
      -18*k*(-a+2*c-e+k) := by
  unfold inner
  ring

variable {r a b c d e f k : ℤ}

def Shift (r a b c d e f k : ℤ) : Prop :=
  Reads (r+k) (a-3*k) (b+3*k) (c-2*k) (d+3*k) (e-3*k) (f+k) r a b c d e f

theorem Shift.plane (h : Shift r a b c d e f k) (hk : k ≠ 0) :
    -3*r-4*a+b+4*c+2*d+5*k = 0 ∧
    2*b+4*c+d-4*e-3*f+5*k = 0 ∧ -a+2*c-e+k = 0 := by
  unfold Shift at h
  have ha := congrArg (mom 2) h.left
  have hb := congrArg (mom 2) h.right
  have hc := congrArg (mom 2) h.five
  rw [m2_six,m2_six,add_left_inj,← sub_eq_zero,left_delta] at ha
  rw [m2_six,m2_six,add_left_inj,← sub_eq_zero,right_delta] at hb
  rw [m2_core,m2_core,add_left_inj,← sub_eq_zero,core_delta] at hc
  simp [hk] at ha hb hc
  omega

end
end Burau4.Compass.Seven
