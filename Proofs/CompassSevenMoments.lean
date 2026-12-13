import Proofs.CompassSevenReadings

/-! Integer moments of Laurent coefficients, including the three low derivatives at 1. -/
namespace Burau4.Compass.Seven
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


def mom (j : ℕ) : R →+ ℤ where
  toFun x := Finsupp.liftAddHom (fun i : ℤ => AddMonoidHom.mulRight (i^j)) x.coeff
  map_zero' := by simp
  map_add' x y := by rw [AddMonoidAlgebra.coeff_add,map_add]

theorem mom_t (j : ℕ) (i : ℤ) : mom j (T i) = i^j := by
  change Finsupp.liftAddHom (fun k : ℤ => AddMonoidHom.mulRight (k^j)) (Finsupp.single i 1) = _
  rw [Finsupp.liftAddHom_apply_single]
  exact one_mul _

theorem pm (x : R) (i : ℤ) :
    P*x*T i = x*T (i-1) + x*T i + x*T (i+1) := by
  rw [P,Sides.S,sub_eq_add_neg,T_add,show i-1 = i+(-1) by omega,T_add]
  ring

theorem p1 (j : ℕ) (i : ℤ) :
    mom j (P * T i) = (i-1)^j + i^j + (i+1)^j := by
  simpa only [mul_one,one_mul,map_add,mom_t] using congrArg (mom j) (pm 1 i)

theorem p_next (j k : ℕ) (i : ℤ) :
    mom j (P^(k+1)*T i) =
      mom j (P^k*T (i-1)) + mom j (P^k*T i) + mom j (P^k*T (i+1)) := by
  rw [pow_succ',pm,map_add,map_add]

theorem j_mom (j : ℕ) (i : ℤ) :
    mom j (J*T i) = i^j - mom j (P^2*T i) := by
  rw [J,← pow_two,sub_mul,one_mul,map_sub,mom_t]

theorem p2 (j : ℕ) (i : ℤ) :
    mom j (P^2*T i) = mom j (P*T (i-1)) + mom j (P*T i) + mom j (P*T (i+1)) := by
  simpa only [pow_one] using p_next j 1 i

theorem p3 (j : ℕ) (i : ℤ) :
    mom j (P^3*T i) = mom j (P^2*T (i-1)) + mom j (P^2*T i) + mom j (P^2*T (i+1)) :=
  p_next j 2 i


theorem m0p1 (i : ℤ) : mom 0 (P*T i) = 3 := by
  simp only [p1]
  ring

theorem m0p2 (i : ℤ) : mom 0 (P^2*T i) = 9 := by
  simp only [p2,m0p1]
  ring

theorem m0p3 (i : ℤ) : mom 0 (P^3*T i) = 27 := by
  simp only [p3,m0p2]
  ring

theorem m1p1 (i : ℤ) : mom 1 (P*T i) = 3*i^1 := by
  simp only [p1]
  ring

theorem m1p2 (i : ℤ) : mom 1 (P^2*T i) = 9*i^1 := by
  simp only [p2,m1p1]
  ring

theorem m1p3 (i : ℤ) : mom 1 (P^3*T i) = 27*i^1 := by
  simp only [p3,m1p2]
  ring

theorem m2p1 (i : ℤ) : mom 2 (P*T i) = 3*i^2+2 := by
  simp only [p1]
  ring

theorem m2p2 (i : ℤ) : mom 2 (P^2*T i) = 9*i^2+12 := by
  simp only [p2,m2p1]
  ring

theorem m2p3 (i : ℤ) : mom 2 (P^3*T i) = 27*i^2+54 := by
  simp only [p3,m2p2]
  ring

theorem m3p1 (i : ℤ) : mom 3 (P*T i) = 3*i^3+6*i := by
  simp only [p1]
  ring

theorem m3p2 (i : ℤ) : mom 3 (P^2*T i) = 9*i^3+36*i := by
  simp only [p2,m3p1]
  ring

theorem m3p3 (i : ℤ) : mom 3 (P^3*T i) = 27*i^3+162*i := by
  simp only [p3,m3p2]
  ring
end
end Burau4.Compass.Seven
