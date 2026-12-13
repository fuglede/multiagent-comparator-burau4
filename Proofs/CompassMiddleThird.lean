import Proofs.CompassMiddleSharp

/-! Collect exponents modulo three, keeping the integral quadratic form. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

def third (r : ℤ) : R →+ ℤ where
  toFun x := Finsupp.liftAddHom (fun i : ℤ =>
    AddMonoidHom.mulRight (if i%3=r then (1:ℤ) else 0)) x.coeff
  map_zero' := by simp
  map_add' x y := by rw [AddMonoidAlgebra.coeff_add,map_add]

theorem third_T (r i : ℤ) : third r (T i)=if i%3=r then 1 else 0 := by
  change Finsupp.liftAddHom (fun j : ℤ =>
    AddMonoidHom.mulRight (if j%3=r then (1:ℤ) else 0)) (Finsupp.single i 1) = _
  rw [Finsupp.liftAddHom_apply_single]
  exact one_mul _

theorem third_one : third 0 1=1 := by rw [← T_zero,third_T]; decide

theorem sum_third (f : R) : third 0 f + third 1 f + third 2 f = mom 0 f := by
  induction f using LaurentPolynomial.induction_on' with
  | add x y a b => rw [map_add,map_add,map_add,map_add]; omega
  | C_mul_T i a =>
    rw [show LaurentPolynomial.C a*T i=a • (T i:R) by simp [zsmul_eq_mul]]
    simp only [map_zsmul,third_T,mom_t,pow_zero]
    simp only [zsmul_eq_mul,mul_one]
    split_ifs <;> omega

theorem third_weight (f : R) : third 0 (Resolve.weight*f)=mom 0 f-third 0 f := by
  induction f using LaurentPolynomial.induction_on' with
  | add x y a b => rw [mul_add,map_add,map_add,map_add]; omega
  | C_mul_T i a =>
    rw [show LaurentPolynomial.C a*T i=a • (T i:R) by simp [zsmul_eq_mul],
      mul_smul_comm,Resolve.weight,add_mul,← T_add,← T_add]
    simp only [map_zsmul,map_add,third_T,mom_t,pow_zero]
    simp only [zsmul_eq_mul,mul_add,mul_one]
    split_ifs <;> omega

theorem third_pair_T (f : R) (i : ℤ) :
    third 0 (f*invert (T i))=third 0 f*third 0 (T i) +
      third 1 f*third 1 (T i)+third 2 f*third 2 (T i) := by
  induction f using LaurentPolynomial.induction_on' with
  | add x y a b => rw [add_mul,map_add,a,b,map_add,map_add,map_add]; ring
  | C_mul_T j a =>
    have w : (if (j+ -i)%3=0 then (1:ℤ) else 0)=
        (if j%3=0 then 1 else 0)*(if i%3=0 then 1 else 0)+
        (if j%3=1 then 1 else 0)*(if i%3=1 then 1 else 0)+
        (if j%3=2 then 1 else 0)*(if i%3=2 then 1 else 0) := by
      split_ifs <;> omega
    rw [show LaurentPolynomial.C a*T j=a • (T j:R) by simp [zsmul_eq_mul],
      smul_mul_assoc,invert_T,← T_add]
    simp only [map_zsmul,third_T,w]
    simp only [zsmul_eq_mul]
    ring

theorem third_pair (f g : R) :
    third 0 (f*invert g)=third 0 f*third 0 g +
      third 1 f*third 1 g+third 2 f*third 2 g := by
  induction g using LaurentPolynomial.induction_on' with
  | add x y a b => rw [map_add,mul_add,map_add,a,b,map_add,map_add,map_add]; ring
  | C_mul_T i a =>
    rw [show LaurentPolynomial.C a*T i=a • (T i:R) by simp [zsmul_eq_mul],
      map_zsmul,mul_smul_comm,map_zsmul,third_pair_T,map_zsmul,map_zsmul,map_zsmul]
    simp only [zsmul_eq_mul]
    ring

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
