import Proofs.CompassMiddleFinite

/-! The last entry has zero logarithmic derivative at minus one. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

open Pole Gate
variable {x : F2} {v : Col}

theorem alt_vanish {f : R} (e : B 0 ∣ f) : alt 0 f=0 := by
  obtain ⟨g,rfl⟩ := e
  simp [B,(alt_mul _ _).1,alt_T,alt_one,Pole.parity]

theorem flat_last_move (u : Descent.Orbit v) (t : alt 1 v.c=0) :
    alt 1 (Col.step v).c=0 := by
  have a : alt 0 (C' 0)=0 := by
    simp [C',alt_T,alt_one,Pole.parity]
  have b : alt 1 P=0 := by
    norm_num [P,Sides.S,alt_T,alt_one,Pole.parity]
  simp only [Col.step,Col.pair,mirror,map_add,(alt_mul _ _).2.1,a,b,t,
    alt_vanish u.right,mul_zero,zero_mul,zero_add]

theorem stable (x y : F2) (t : alt 1 (tailCol y).c=0) :
    alt 1 (tailCol (x*y)).c=0 := by
  induction x using FreeGroup.induction_on generalizing y with
  | one => rwa [one_mul]
  | of d =>
    cases d
    · change alt 1 (tailCol (axisGen*y)).c=0
      rw [← zpow_one axisGen,last_axis]
      exact t
    change alt 1 (tailCol (crossGen*y)).c=0
    rw [last_pos]
    exact flat_last_move (tail_orbit _) t
  | inv_of d _ =>
    cases d
    · change alt 1 (tailCol (axisGen⁻¹*y)).c=0
      rw [← zpow_neg_one axisGen,last_axis]
      exact t
    change alt 1 (tailCol (crossGen⁻¹*y)).swap.c=0
    rw [last_neg]
    exact flat_last_move (orbit_swap (tail_orbit _)) t
  | mul a b ha hb => rw [mul_assoc]; exact ha _ (hb _ t)

theorem flat_last (x : F2) : alt 1 (tailCol x).c=0 := by
  rw [← mul_one x]
  apply stable
  rw [tail_one,show origin.c=1 from rfl,alt_one,pow_one]

theorem alt_tie (x : F2) :
    alt 1 (Col.plus (tailCol x)) - alt 1 (Col.minus (tailCol x)) =
    -alt 0 (Col.plus (tailCol x)) := by
  have a := alt_vanish (tail_orbit x).left
  have b := alt_vanish (tail_orbit x).right
  norm_num [Col.plus,Col.minus,(alt_mul _ _).2.1,(alt_mul _ _).1,alt_T,Pole.parity,
    a,b,flat_last]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
