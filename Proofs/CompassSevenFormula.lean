import Proofs.CompassSevenMoments

/-! A symmetric Laurent polynomial for the middle coordinate of six singleton turns. -/
namespace Burau4.Compass.Seven
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


theorem four_eq (b c d e : ℤ) :
    stepFour b c d e = P*T (b-e) - T (d-e) - T (b-c) := Sides.expand _ _ _ _

theorem core_eq (a b c d e : ℤ) :
    core a b c d e = P^3*T (a-e) - P^2*T (a-c) - P^2*T (c-e) + J*T (a-e+(d-b)) := by
  rw [core]
  ring

theorem six_eq (r a b c d e : ℤ) :
    stepSix r a b c d e =
      P^3*T (r-e) + P*T (r-a) + P*T (d-e) + P*T (b-c)
      - P^2*T (r-c) - P^2*T (b-e)
      + J*T (r-a+(c-e)) + J*T (r-e+(d-b)) := by
  have ht (x : R) (u v : ℤ) : T u*(x*T v) = x*T (u+v) := by rw [T_add,mul_left_comm]
  rw [stepSix,aux,core_eq,four_eq,mul_add,mul_add,mul_add,mul_sub,mul_sub,
    ht,ht,ht,ht,← T_add (r-a) (c-e),sub_add_sub_cancel,sub_add_sub_cancel,
    show r-a+(a-e+(d-b)) = r-e+(d-b) by omega]
  unfold J
  ring

theorem m0_six (r a b c d e : ℤ) : mom 0 (stepSix r a b c d e) = 2 := by
  rw [six_eq]
  simp only [map_add,map_sub,j_mom,m0p3,m0p2,m0p1,pow_zero]
  decide

theorem m1_six (r a b c d e : ℤ) :
    mom 1 (stepSix r a b c d e) = 5*r + 5*a + 2*b - 2*c - 5*d - 5*e := by
  rw [six_eq]
  simp only [map_add,map_sub,j_mom,m1p3,m1p2,m1p1]
  ring

theorem m1_core (a b c d e : ℤ) :
    mom 1 (core a b c d e) = 10*(a-e) + 8*(b-d) := by
  rw [core_eq]
  simp only [map_add,map_sub,j_mom,m1p3,m1p2]
  ring


theorem m_shift (k : ℤ) (x : R) :
    mom 1 (T k*x) = k * mom 0 x + mom 1 x := by
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,map_add]; ring
  | C_mul_T n a =>
    rw [show C a * T n = (a : ℤ) • (T n : R) by simp [zsmul_eq_mul],
      mul_smul_comm,← T_add,map_zsmul,map_zsmul,map_zsmul,mom_t,mom_t,mom_t]
    simp
    ring

theorem m0_P (x : R) : mom 0 (P*x) = 3*mom 0 x := by
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add]; ring
  | C_mul_T n a =>
    rw [show C a * T n = (a : ℤ) • (T n : R) by simp [zsmul_eq_mul],
      mul_smul_comm,map_zsmul,map_zsmul,m0p1,mom_t]
    simp [mul_comm]

theorem m_scaled (r a b c d e : ℤ) :
    mom 1 (T (-r)*(stepFour b c d e + P*stepSix r a b c d e)) =
      -7*r + 2*b + c - d - 2*e + mom 1 (P*stepSix r a b c d e) := by
  rw [m_shift,map_add,m0_P,m0_six,four_eq]
  simp only [map_add,map_sub,m0p1,m1p1,mom_t]
  ring
end
end Burau4.Compass.Seven
