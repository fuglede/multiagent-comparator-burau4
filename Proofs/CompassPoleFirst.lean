import Proofs.CompassPoleFrame

/-! The linear coefficient of an arbitrary power at an arbitrary level. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


theorem low_rule (n d e k : ℤ) (hd : d=0 ∨ d=1) :
    perm d * firstM n d * axis0 e + perm d * genM n d e ((1-2*d)*k) =
    J0 (k*e) * perm d + axis0 e * (perm d * firstM n d) := by
  rcases hd with rfl|rfl <;> simp [perm]
  all_goals simp [firstM,axis0,J0,genM,R0]; ring_nf; simp

theorem gen_linear (i k : ℤ) :
    linear (generator i k) = genM (i/2) (i%2) (parity k) (rate i k) := by
  have a := crossing i
  have h := congrArg linear (commute_gen i k)
  rw [linear_mul,linear_mul,(axis_tables k).1,(axis_tables k).2.1,gen_base,
    a.low,a.base,← low_rule _ _ _ _ a.tag] at h
  have u := add_left_cancel h
  have hi : valueN (crossGen^(-i))*perm (i%2) = 1 := by
    rw [← a.base,← value_mulN,← zpow_add,neg_add_cancel,zpow_zero,neutral.base]
  simpa only [rate,← mul_assoc,hi,one_mul] using congrArg (valueN (crossGen^(-i)) * ·) u

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
