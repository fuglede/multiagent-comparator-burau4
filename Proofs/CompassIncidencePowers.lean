import Proofs.CompassIncidenceStats

/-! Closed form for the value of the crossing and the data of one syllable. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


open Matrix

theorem crossing_matrix (j : ℤ) :
    powerB j = !![1-j^2, 1-(j+1)^2, -2*j*(j+1);
                  j*(2-j), 1-j^2, 2*j*(1-j);
                  j*(j-1), j*(j+1), 1+2*j^2] := by
  induction j using Int.induction_on with
  | zero =>
    simp only [powerB,zpow_zero,V_one]
    ext r s; fin_cases r <;> fin_cases s <;> decide
  | succ n ih =>
    rw [show powerB ((n:ℤ)+1) = L * powerB n by
      rw [powerB,add_comm,zpow_add,zpow_one,V_mul,cross_V.1]; rfl,ih]
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [L,Matrix.mul_apply,Fin.sum_univ_three] <;> ring
  | pred n ih =>
    rw [show powerB (-(n:ℤ)-1) = Linv * powerB (-n) by
      rw [powerB,sub_eq_add_neg,add_comm,zpow_add,zpow_neg_one,V_mul,cross_V.2]; rfl,ih]
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Linv,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

def entry (j k : ℤ) : Stats :=
  ⟨k,(1-2*j)*k,k*penalty j,k*bias j,k^2*bias j + 2*k*bias j + 3*k*penalty j⟩

theorem first_gen (j k : ℤ) : First (generator j k) (entry j k) := by
  have he : D (generator j k) = powerB (-j) * J0 k * powerB j := gen_slope j k
  refine ⟨gen_value j k,?_,?_,?_,?_,?_⟩ <;>
    simp [he,crossing_matrix,entry,bias,penalty,J0,rowSum,Matrix.mul_apply,Fin.sum_univ_three] <;>
    ring

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
