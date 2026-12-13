import Proofs.CompassMiddleGap

/-! The shortest possible nonreference width is attained by a single turn. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

open Gate

theorem single_turn : observable (axisGen*crossGen) =
    (T 1+1)+(T (-1) + -T (-3)) := by
  have t : tailCol crossGen=Col.step origin := by
    simpa [tail_one] using last_pos 1
  rw [observable,← zpow_one axisGen,last_axis,t]
  simp only [Col.flat,change,swap,Col.step,Col.pair,origin,mirror,P,B,Sides.S,
    mul_zero,zero_add,add_zero,T_zero,mul_one,one_mul,sub_eq_add_neg,
    mul_add,add_mul,mul_neg,neg_mul,← T_add]
  norm_num
  ring

theorem sharp : width (observable (axisGen*crossGen))=4 := by
  rw [single_turn]
  have e := (ends_T 1).add ends_one (by decide) (by decide)
  have f := (ends_T (-1)).add (ends_T (-3)).neg (by decide) (by decide)
  rw [(measure (e.add f (by decide) (by decide))).2.1]
  decide

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
