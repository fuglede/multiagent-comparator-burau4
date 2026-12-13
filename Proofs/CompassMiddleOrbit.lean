import Proofs.CompassOffsetsObstruction

/-! A scalar fixed by left crossing powers and right axis powers. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

open Gate
variable {x : F2} {v : Col}

theorem orbit_swap (u : Descent.Orbit v) : Descent.Orbit v.swap :=
  ⟨by change sq v.y + sq v.x + Sides.S*sq v.c = _; rw [add_comm (sq v.y), u.norm],u.right,u.left⟩

theorem transport (x y : F2) (u : Descent.Orbit (tailCol y)) :
    Descent.Orbit (tailCol (x*y)) := by
  induction x using FreeGroup.induction_on generalizing y with
  | one => rwa [one_mul]
  | of d =>
    cases d
    · change Descent.Orbit (tailCol (axisGen*y))
      rw [← zpow_one axisGen,last_axis]
      exact u.move false 1
    change Descent.Orbit (tailCol (crossGen*y))
    rw [last_pos]; exact u.step
  | inv_of d _ =>
    cases d
    · change Descent.Orbit (tailCol (axisGen⁻¹*y))
      rw [← zpow_neg_one axisGen,last_axis]
      exact u.move false (-1)
    have t := (orbit_swap u).step
    rw [← last_neg] at t
    exact orbit_swap t
  | mul a b ha hb => rw [mul_assoc]; exact ha _ (hb _ u)

theorem tail_one : tailCol 1 = origin := by simp [tailCol,origin,X_one]

theorem tail_orbit (x : F2) : Descent.Orbit (tailCol x) := by
  rw [← mul_one x]
  exact transport x 1 (by rw [tail_one]; exact Descent.Orbit.initial)

def observable (x : F2) := Col.flat (tailCol x)

theorem observable_left (i : ℤ) (x : F2) : observable (crossGen^i*x) = observable x := by
  have e := congrArg Col.flat (last_read i x)
  rw [Col.flat_run] at e
  unfold look at e
  split at e
  · rw [flat_swap,flat_swap] at e; exact e
  exact e

theorem tail_right (x : F2) (j : ℤ) : tailCol (x*axisGen^j) = tailCol x := by
  simp [tailCol,X_mul,axis_matrix,diagonalStep]

theorem observable_right (x : F2) (j : ℤ) : observable (x*axisGen^j) = observable x := by
  rw [observable,tail_right]; rfl

theorem centre (x : F2) : ∃ i : ℤ, V (crossGen^(-i)*x) = 1 := by
  obtain ⟨i,e⟩ := power_value x
  exact ⟨i, by rw [V_mul,e,powerB,← V_mul,← zpow_add,neg_add_cancel,zpow_zero,V_one]⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
