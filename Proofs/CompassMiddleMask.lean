import Proofs.CompassMiddleCriterion

/-! A nonnegative mask inverts multiplication by z plus its inverse at the constant coefficient. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

open Pole

def mask (i : ℤ) := if |i|%4=3 then (1:ℤ) else 0

def sample : R →+ ℤ where
  toFun x := Finsupp.liftAddHom (fun i : ℤ => AddMonoidHom.mulRight (mask i)) x.coeff
  map_zero' := by simp
  map_add' x y := by rw [AddMonoidAlgebra.coeff_add,map_add]

theorem sample_T (i : ℤ) : sample (T i)=mask i := by
  change Finsupp.liftAddHom (fun k : ℤ => AddMonoidHom.mulRight (mask k)) (Finsupp.single i 1) = _
  rw [Finsupp.liftAddHom_apply_single]
  exact one_mul _

theorem sample_one : sample 1=0 := by rw [← T_zero,sample_T]; decide

theorem sample_sum (x : R) :
    sample x = ∑ i ∈ x.coeff.support, x.coeff i * mask i := by
  change Finsupp.liftAddHom _ x.coeff = _
  rw [Finsupp.liftAddHom_apply]
  rfl

theorem mask_pair (i : ℤ) :
    2*(mask (1+i)+mask (-1+i))=1+Pole.parity i-2*(if i=0 then 1 else 0) := by
  unfold mask Pole.parity
  rw [abs_eq_max_neg,abs_eq_max_neg]
  split_ifs <;> omega

theorem sample_mul (x : R) : 2*sample (Resolve.weight*x) =
    mom 0 x+alt 0 x-2*x.coeff 0 := by
  induction x using LaurentPolynomial.induction_on' with
  | add p q a b =>
    rw [mul_add,map_add,map_add,map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    omega
  | C_mul_T i a =>
    have t : LaurentPolynomial.C a*T i=a • (T i:R) := by simp [zsmul_eq_mul]
    rw [t,mul_smul_comm,map_zsmul,map_zsmul,map_zsmul,AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply,Resolve.weight,add_mul,← T_add,← T_add,map_add,sample_T,sample_T]
    have u : (T i:R).coeff 0=if i=0 then 1 else 0 := by
      change Finsupp.single i (1:ℤ) 0=_
      rw [Finsupp.single_apply]
    simp only [u,mom_t,alt_T,pow_zero,mul_one,zsmul_eq_mul]
    linear_combination a * mask_pair i

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
