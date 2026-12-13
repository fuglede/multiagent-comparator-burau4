import Proofs.CompassModesBounds

/-! The exceptional change of level in the eigenform basis. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

variable {v : Col} {f g p h k i j a b : ℤ}

theorem scalar_peak : Col.Peak P 1 := by
  rw [P,Sides.S,sub_eq_add_neg,neg_add,neg_neg,neg_neg]
  exact ((peak_T 1).add (peak_T (-1)).cap (by decide)).after peak_one.cap (by decide)

theorem z2 : (T 2:R)=T 1*T 1 := by rw [← T_add]; rfl

theorem plus_switch (v : Col) :
    T (-2)*Col.plus (Col.change (-2) v) =
      slope*spread*Col.flat v - (T (-1)*P)*Col.minus v := by
  rw [Col.plus_change,slope,spread,powers]
  linear_combination ((T (-1)+T (-1)*T (-1)+T 1*T (-1)+1)*Col.flat v -
    T (-1)*P*Col.minus v)*Col.unit_T

theorem flat_switch (v : Col) :
    Col.flat (Col.change (-2) v) + slope*Col.plus v =
      (slope+T (-2))*Col.flat v + (1+T 1)*P*(Col.flat v-Col.minus v) := by
  simp only [Col.flat,Col.change,neg_neg,z2,powers,slope,Col.plus,Col.minus,P,Sides.S]
  linear_combination ((T 1+2+T (-1))*v.y +
    (T 1*T 1+T 1+2*T 1*T (-1)+T (-1)*T (-1)+2*T (-1)+1)*v.c)*Col.unit_T



theorem uv : Mark (slope*spread) 0 1 := slope_mark.mul spread_mark

theorem Frame.plus_err (e : Frame v p f a b) :
    Col.Cap (T (-2)*Col.plus (Col.change (-2) v) - slope*spread*Col.flat v) (f-3) := by
  rw [plus_switch,sub_right_comm,sub_self,zero_sub]
  exact ((scalar_peak.cap.shift (-1)).mul e.low).neg.mono (by omega)

theorem Frame.flat_err (e : Frame v p f a b) (l : 5 ≤ p-f) :
    Col.Cap (T (f-p)*Col.flat (Col.change (-2) v) + slope*(T (f-p)*Col.plus v)) (f-3) := by
  rw [mul_left_comm slope,← mul_add,flat_switch,sub_eq_add_neg (Col.flat v)]
  have z := (peak_T 1).after peak_one.cap (by decide)
  have w := (slope_mark.peak (by decide)).add (peak_T (-2)).cap (by decide)
  have t := e.eq.cap.add e.low.neg (j:=f) le_rfl (by omega)
  have r := (w.cap.mul e.eq.cap).add ((z.mul scalar_peak).cap.mul t)
    (j:=f+2) (by omega) (by omega)
  exact (r.shift (f-p)).mono (by omega)

theorem Frame.plus_mark (e : Frame v p f a b) :
    Mark (Col.plus (Col.change (-2) v)) (f+2) b := by
  have t := uv.mul e.eq
  rw [zero_add,one_mul] at t
  have h := smaller t e.plus_err (by omega)
  rw [add_comm, sub_add_cancel] at h
  have z := h.shift 2
  rw [← mul_assoc,← T_add,add_neg_cancel,T_zero,one_mul,add_comm] at z
  exact z
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
