import Proofs.CompassPoleFirst

/-! Only two entries of the second derivative are needed. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


theorem quad_rule (A G : Mat) (n d e k r : ℤ)
    (hd : d=0 ∨ d=1) (ha : A 2 0 = (1-2*d)*(-n))
    (h : A * axis0 e + (2:ℕ) • (perm d * firstM n d * genM n d e r) + perm d * G =
    !![e*k^2,0,0;0,e*k^2,0;0,0,0] * perm d +
    (2:ℕ) • (J0 (k*e) * (perm d * firstM n d)) + axis0 e * A) :
    G 1 0 = -4*(e-1)*n*(n+d) ∧ G 2 0 = -n*(1-e+2*r*e) := by
  rw [two_smul,two_smul] at h
  have u := congrArg (fun M : Mat => M 2 0) h
  have v := congrArg (fun M : Mat => M (if d=0 then 1 else 0) 0) h
  rcases hd with rfl|rfl <;>
    simp [perm,axis0,R0,firstM,genM,J0,Matrix.mul_apply,Matrix.vecMul,dotProduct,
      Fin.sum_univ_three,ha] at u v
  · constructor
    · linear_combination v
    · linear_combination u
  · constructor
    · linear_combination v
    · linear_combination -u

theorem gen_quad (i k : ℤ) :
    quad (generator i k) 1 0 = -4*(parity k-1)*(i/2)*(i/2+i%2) ∧
    quad (generator i k) 2 0 = -(i/2)*(1-parity k+2*rate i k*parity k) := by
  have a := crossing i
  have h := congrArg quad (commute_gen i k)
  obtain ⟨v,l,q⟩ := axis_tables k
  rw [quad_mul,quad_mul,v,l,q,gen_base,gen_linear,a.low,a.base] at h
  exact quad_rule _ _ _ _ _ _ _ a.tag a.last h

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
