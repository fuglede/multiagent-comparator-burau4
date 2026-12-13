import Proofs.CompassIncidenceJump

/-! Three eigenforms of the crossing and a vanishing coefficient at the exceptional switch. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


namespace Col

def plus (v : Col) := v.x + T 1*v.y + (T 1 + T (-1))*v.c
def flat (v : Col) := v.x + v.y + (1+T (-1))*v.c
def minus (v : Col) := v.x + T (-1)*v.y + T (-1)*(T 1+T (-1))*v.c

theorem unit_T : T 1*T (-1) = (1:R) := by rw [← T_add,add_neg_cancel,T_zero]

theorem plus_step (v : Col) : plus (step v) = T 1*plus v := by
  simp only [plus,step,pair,mirror,P,B,C',Sides.S,T_zero,one_mul,mul_one,neg_zero]
  linear_combination v.y*unit_T

theorem flat_step (v : Col) : flat (step v) = flat v := by
  simp only [flat,step,pair,mirror,P,B,C',Sides.S,T_zero,one_mul,mul_one,neg_zero]
  linear_combination v.y*unit_T

theorem minus_step (v : Col) : minus (step v) = T (-1)*minus v := by
  simp only [minus,step,pair,mirror,P,B,C',Sides.S,T_zero,one_mul,mul_one,neg_zero]
  linear_combination ((T 1+1+T (-1))*v.y + (T 1+T (-1))*v.c)*unit_T

theorem plus_run (n : ℕ) (v : Col) : plus (run n v) = T n*plus v := by
  induction n with
  | zero => simp [run_zero]
  | succ n ih =>
    rw [run_succ,plus_step,ih,← mul_assoc,← T_add,Nat.cast_succ,add_comm]

theorem flat_run (n : ℕ) (v : Col) : flat (run n v) = flat v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ,flat_step,ih]

theorem minus_run (n : ℕ) (v : Col) : minus (run n v) = T (-(n:ℤ))*minus v := by
  induction n with
  | zero => simp [run_zero]
  | succ n ih =>
    rw [run_succ,minus_step,ih,← mul_assoc,← T_add,Nat.cast_succ,neg_add_rev]

theorem plus_change (v : Col) :
    plus (change (-2) v) = (1+T 1)*(T 1+T (-1))*flat v + -(T 1*P)*minus v := by
  have h : (T (-2) : R) = T (-1)*T (-1) := by rw [← T_add]; rfl
  have e : (T 2 : R) = T 1*T 1 := by rw [← T_add]; rfl
  simp only [plus,change,flat,minus,neg_neg,h,e,P,Sides.S]
  linear_combination (T (-1)*v.x + (T 1+T (-1))*v.y +
    (T 1+T (-1))*(T 1+T (-1))*v.c)*unit_T

end Col

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
