import Proofs.CompassMiddleSigns

/-! At the fourth roots of unity the middle eigenform is constant on the whole group. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

open Gate
def period : R := T 4-1

theorem period_step (k : ℤ) (e : k=1 ∨ k= -1) :
    period ∣ (T k-1)*B 0 := by
  have t : (1-T 1)*B 0 = period*T (-2) := by
    simp only [B,Sides.S,T_zero,one_mul,period,sub_mul,add_mul,mul_add,mul_one,
      neg_mul,mul_neg,← T_add]
    norm_num
    ring
  rcases e with rfl|rfl
  · rw [← neg_sub,neg_mul,t]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  rw [show (T (-1):R)-1 = T (-1)*(1-T 1) by
        rw [mul_sub,mul_one,mul_comm (T (-1)) (T 1),Col.unit_T],mul_assoc,t]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem axis_period (k : ℤ) (e : k=1 ∨ k= -1) (x : F2) :
    period ∣ observable (axisGen^k*x)-observable x := by
  obtain ⟨p,hp⟩ := (tail_orbit x).left
  obtain ⟨q,hq⟩ := (tail_orbit x).right
  have t : observable (axisGen^k*x)-observable x =
      (T (-k)-1)*B 0*p+(T k-1)*B 0*q := by
    rw [observable,last_axis,observable]
    change T (-k)*(tailCol x).x+T k*(tailCol x).y+Modes.slope*(tailCol x).c -
      ((tailCol x).x+(tailCol x).y+Modes.slope*(tailCol x).c) = _
    rw [hp,hq]
    ring
  rw [t]
  exact dvd_add (dvd_mul_of_dvd_left (period_step (-k) (by omega)) _)
    (dvd_mul_of_dvd_left (period_step k e) _)

theorem diff_period (x y : F2) : period ∣ observable (x*y)-observable y := by
  induction x using FreeGroup.induction_on generalizing y with
  | one => simp
  | of d =>
    cases d
    · simpa only [zpow_one,axisGen] using axis_period 1 (.inl rfl) y
    change period ∣ observable (crossGen*y)-observable y
    rw [← zpow_one crossGen,observable_left,sub_self]
    exact dvd_zero _
  | inv_of d _ =>
    cases d
    · simpa only [zpow_neg_one,axisGen] using axis_period (-1) (.inr rfl) y
    change period ∣ observable (crossGen⁻¹*y)-observable y
    rw [← zpow_neg_one crossGen,observable_left,sub_self]
    exact dvd_zero _
  | mul a b ha hb =>
    rw [mul_assoc,← sub_add_sub_cancel _ (observable (b*y))]
    exact dvd_add (ha _) (hb _)

theorem observable_period (x : F2) : period ∣ observable x-Modes.slope := by
  simpa only [mul_one,show observable 1=Modes.slope by
    simp [observable,tail_one,Col.flat,origin,Modes.slope]] using diff_period x 1

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
