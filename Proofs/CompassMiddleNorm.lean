import Proofs.CompassMiddleFactors

/-! Equality of the middle norms reduces the two remaining norms to a binary sum of two. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

open Gate
variable {v : Col} {p f m : R}

theorem dual_minus (v : Col) : Col.minus v.dual = invert (Col.plus v) := by
  simp only [Col.minus,Col.plus,Col.dual,map_add,map_mul,invert_T,neg_neg]
  linear_combination ((T 1+T (-1))*invert v.c)*Col.unit_T

theorem dual_plus (v : Col) : Col.plus v.dual = invert (Col.minus v) := by
  simp only [Col.minus,Col.plus,Col.dual,map_add,map_mul,invert_T,neg_neg]
  ring

theorem conserved (u : Descent.Orbit v) :
    sq (Col.plus v) + sq (Col.minus v) - Resolve.weight*sq (Col.flat v) =
      (2-Resolve.weight)*Sides.S := by
  have t := Resolve.norm_eq u
  rw [dual_minus,dual_plus,dual_flat] at t
  exact t

theorem square_product (f g : R) : sq (f*g)=sq f*sq g := by
  rw [sq,map_mul,mul_mul_mul_comm]; rfl

theorem binary (u : Descent.Orbit v) (a : Col.plus v=Resolve.weight*p)
    (b : Col.minus v=Resolve.weight*m) (c : sq (Col.flat v)=sq Modes.slope) :
    sq p+sq m=1+1 := by
  have n := (conserved u).trans (conserved Descent.Orbit.initial).symm
  have o : Col.plus origin=Resolve.weight := by simp [Col.plus,origin,Resolve.weight]
  have r : Col.minus origin=T (-1)*Resolve.weight := by simp [Col.minus,origin,Resolve.weight]
  have s : Col.flat origin=Modes.slope := by simp [Col.flat,origin,Modes.slope]
  rw [a,b,c,o,r,s,sq_shift,sub_left_inj,square_product,square_product,← mul_add] at n
  have hn : sq Resolve.weight ≠ 0 := by simp [sq,Resolve.weight_peak.ne]
  exact mul_left_cancel₀ hn (by rw [n,mul_add,mul_one])

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
