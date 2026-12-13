import Proofs.CompassPoleMoment

/-! The ordinary and inverse crossing at the sign specialization. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


theorem alt_one (j : ℕ) : alt j 1 = (0:ℤ)^j := by rw [← T_zero,alt_T,parity]; simp

def R0 : Mat := !![0,1,0;1,0,0;0,0,-1]
def R1 : Mat := !![0,0,2;0,0,0;0,-1,0]
def R2 : Mat := !![0,2,-2;0,0,0;0,-1,-2]

theorem cross_tables :
    valueN crossGen = R0 ∧ linear crossGen = R1 ∧ quad crossGen = R2 := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [valueN,linear,quad,cross_X.1,exch,refl,R0,R1,R2,
      B,C',P,Sides.S,alt_T,alt_one,parity,
      (alt_mul _ _).1,(alt_mul _ _).2.1,(alt_mul _ _).2.2]

def axis0 (e : ℤ) : Mat := !![e,0,0;0,e,0;0,0,1]

theorem axis_tables (k : ℤ) :
    valueN (axisGen^k) = axis0 (parity k) ∧ linear (axisGen^k) = J0 (k*parity k) ∧
    quad (axisGen^k) = !![parity k*k^2,0,0;0,parity k*k^2,0;0,0,0] := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [valueN,linear,quad,axis_matrix,axis0,diagonalStep,J0,alt_T,parity_neg,alt_one] <;> ring

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
