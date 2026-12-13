import Proofs.CompassUnitPositive

/-! The new active sum and the change in the last entry are controlled by one polynomial. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.UnitRise
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess
noncomputable section

def defect (v : Col) := T 1*v.y+v.c
def delta (v : Col) := defect v + T (-1)*defect v

theorem update_c (v : Col) : (Col.step v).c=T 1*v.c+delta v := by
  simp only [Col.step,Col.pair,mirror,delta,defect,C',P,Sides.S,neg_zero,T_zero,mul_one]
  linear_combination -v.y*Col.unit_T

theorem update_x (v : Col) : (Col.step v).x+(Col.step v).c= - (T (-2)*defect v) := by
  have t : T (-2)*T 1 = (T (-1) : R) := (T_add _ _).symm
  have z : (T (-2) : R) = T (-1)*T (-1) := by rw [← T_add]; rfl
  simp only [Col.step,Col.pair,mirror,defect,C',P,B,Sides.S,neg_zero,T_zero,mul_one,one_mul]
  linear_combination -v.c*Col.unit_T + v.y*t + v.c*z

variable {v : Col} {h i : ℤ}

theorem delta_cap (u : Col.Cap (defect v) i) : Col.Cap (delta v) i :=
  u.add (u.shift (-1)) le_rfl (by omega)

theorem delta_pos (u : PosAt (defect v) i) : PosAt (delta v) i :=
  u.plus (u.peak.cap.shift (-1)) (by omega)

theorem active_cap (u : Col.Cap (defect v) i) : Col.Cap ((Col.step v).x+(Col.step v).c) (i-2) := by
  rw [update_x]
  exact (u.shift (-2)).neg.mono (by omega)



theorem step_mark (c : Mark v.c h 1) (u : Col.Cap (defect v) h) :
    Mark (Col.step v).c (h+1) 1 := by
  rw [update_c,add_comm h 1]
  exact smaller (c.shift 1) (delta_cap u) (by omega)

theorem step_passive (v : Col) (k : ℤ) :
    T (1+k)*(Col.step v).y+(Col.step v).c = T 1*(T k*v.x+v.c) + delta v := by
  rw [update_c,← add_assoc,mul_add,T_add,mul_assoc]; rfl
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.UnitRise
