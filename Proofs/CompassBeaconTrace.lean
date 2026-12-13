import Proofs.CompassBeaconLinks

/-! Equality is the only degeneration of the two rank-one maps. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

open NormalizedReflectionFrame
variable {x y : F2}

def minor (x y : F2) := base*base-link x y*link y x

theorem minor_symm (x y : F2) : minor x y=minor y x := by
  rw [minor,minor,mul_comm (link x y)]

theorem outer_trace (x : F2) : (outer x).trace=base := by
  rw [outer,trace_vecMulVec,dotProduct_comm]; exact self_link x

theorem outer_pair (x y : F2) : (outer x*outer y).trace=link x y*link y x := by
  rw [outer,outer,vecMulVec_mul_vecMulVec,vecMulVec_smul,trace_smul,trace_vecMulVec,
    dotProduct_comm (point x),smul_eq_mul]; rfl

theorem outer_scale (x : F2) : X (square x)*outer x=(T 4:R) • outer x := by
  have t : outer x*outer x=base • outer x := by
    rw [outer,vecMulVec_mul_vecMulVec,vecMulVec_smul,← self_link x]; rfl
  rw [split_square,add_mul,smul_mul_assoc,one_mul,smul_mul_assoc,t,smul_smul,
    ← add_smul,scalar]

theorem inverse_action (x : F2) :
    X (square x)⁻¹=(T 2:R) • (1:M) + (-(T (-2)*factor)) • outer x := by
  have e : X (square x)*((T 2:R) • (1:M) + (-(T (-2)*factor)) • outer x)=1 := by
    rw [mul_add,mul_smul_comm,mul_one,mul_smul_comm,outer_scale,split_square,
      smul_add,smul_smul,smul_smul,smul_smul,← T_add,add_neg_cancel,T_zero,one_smul,
      add_assoc,← add_smul]
    have w : (T 2:R)*factor+ -(T (-2)*factor)*T 4=0 := by
      rw [neg_mul,mul_right_comm (T (-2)),← T_add]; exact add_neg_cancel _
    rw [w,zero_smul,add_zero]
  have z := congrArg (fun A : M => X (square x)⁻¹ * A) e
  simpa only [← mul_assoc,← X_mul,inv_mul_cancel,X_one,one_mul,mul_one] using z.symm

theorem minor_ne (h : X (square x)≠X (square y)) : minor x y≠0 := by
  intro t
  have r : (X (square x)*X (square y)⁻¹).trace=(X (square y)*X (square y)⁻¹).trace := by
    have c := (sub_eq_zero.mp t).symm
    rw [inverse_action]
    simp only [mul_add,mul_smul_comm,mul_one,trace_add,trace_smul,split_square,
      add_mul,smul_mul_assoc,one_mul,outer_trace,outer_pair,c,self_link]
  rw [← X_mul,← X_mul,mul_inv_cancel,X_one,trace_fin_three (1:M)] at r
  have u := trace_test _ (show (X (square x*(square y)⁻¹)).trace=3 by rw [r]; simp; norm_num)
  apply h
  rw [folded_eq,← mul_inv_eq_one,← map_inv,← map_mul,u]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
