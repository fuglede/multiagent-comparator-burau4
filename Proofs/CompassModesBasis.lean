import Proofs.CompassSpacingFamily

/-! Read a column from its three eigenforms using a common denominator of upper degree zero. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

def denom : R := (1-T (-1))^2
def spread : R := 1+T (-2)
def slope : R := 1+T (-1)

theorem powers : (T (-2):R)=T (-1)*T (-1) := by rw [← T_add]; rfl

theorem denom_peak : Col.Peak denom 0 := by
  have p := peak_one.add (peak_T (-1)).neg.cap (by decide)
  rw [denom,pow_two,sub_eq_add_neg]
  exact p.mul p

theorem spread_mark : Mark spread 0 1 :=
  smaller mark_one (peak_T (-2)).cap (by decide)

theorem slope_mark : Mark slope 0 1 :=
  smaller mark_one (peak_T (-1)).cap (by decide)

theorem x_formula (v : Col) :
    denom*v.x=spread*Col.flat v-T (-1)*Col.plus v-T (-1)*Col.minus v := by
  simp only [denom,spread,powers,Col.flat,Col.plus,Col.minus]
  linear_combination (v.y + (1+T (-1))*v.c)*Col.unit_T

theorem y_formula (v : Col) :
    denom*v.y=spread*Col.flat v-T (-2)*Col.plus v-Col.minus v := by
  simp only [denom,spread,powers,Col.flat,Col.plus,Col.minus]
  linear_combination (T (-1)*v.y + (1+T (-1))*v.c)*Col.unit_T

theorem c_formula (v : Col) :
    denom*v.c=T (-1)*Col.plus v-slope*Col.flat v+Col.minus v := by
  simp only [denom,slope,Col.flat,Col.plus,Col.minus]
  linear_combination -(v.y+2*v.c)*Col.unit_T

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
