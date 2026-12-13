import Proofs.CompassMiddlePeriod

/-! A negative coefficient must have a positive partner four or more positions away. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {x : F2}

def bin (r : ℤ) : R →+ ℤ where
  toFun x := Finsupp.liftAddHom (fun i : ℤ =>
    AddMonoidHom.mulRight (if i%4=r then (1:ℤ) else 0)) x.coeff
  map_zero' := by simp
  map_add' x y := by rw [AddMonoidAlgebra.coeff_add,map_add]

theorem bin_T (r i : ℤ) : bin r (T i)=if i%4=r then 1 else 0 := by
  change Finsupp.liftAddHom (fun j : ℤ =>
    AddMonoidHom.mulRight (if j%4=r then (1:ℤ) else 0)) (Finsupp.single i 1) = _
  rw [Finsupp.liftAddHom_apply_single]
  exact one_mul _

theorem bin_period (r : ℤ) (f : R) : bin r (period*f)=0 := by
  induction f using LaurentPolynomial.induction_on' with
  | add a b u v => rw [mul_add,map_add,u,v,zero_add]
  | C_mul_T i a =>
    rw [show LaurentPolynomial.C a*T i=a • (T i:R) by simp [zsmul_eq_mul],
      mul_smul_comm,map_zsmul,period,sub_mul,one_mul,← T_add,map_sub,bin_T,bin_T,
      show (4+i)%4=i%4 by omega,sub_self,smul_zero]

theorem bin_value (x : F2) (r : ℤ) :
    bin r (observable x)=(if 0=r then 1 else 0)+(if 3=r then 1 else 0) := by
  obtain ⟨f,t⟩ := observable_period x
  have n := congrArg (bin r) t
  rw [map_sub,bin_period,sub_eq_zero] at n
  rw [n,Modes.slope,← T_zero,map_add,bin_T,bin_T]
  rfl

theorem partner {i : ℤ} (e : (observable x).coeff i < 0) :
    ∃ j : ℤ, j%4=i%4 ∧ 0 < (observable x).coeff j := by
  have w : 0 ≤ bin (i%4) (observable x) := by rw [bin_value]; split_ifs <;> decide
  have s (r : ℤ) (f : R) : bin r f =
      ∑ k ∈ f.coeff.support, f.coeff k*(if k%4=r then 1 else 0) := by
    change Finsupp.liftAddHom _ f.coeff = _
    rw [Finsupp.liftAddHom_apply]
    rfl
  rw [s] at w
  by_contra! h
  apply w.not_gt
  apply Finset.sum_neg' _ ⟨i,Finsupp.mem_support_iff.mpr e.ne,by simpa using e⟩
  intro k _
  split
  next u => simpa using h k u
  simp

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
