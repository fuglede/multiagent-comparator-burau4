import Proofs.CompassIncidenceSecond

/-! The second logarithmic derivative is determined by the first on each cyclic factor. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


open Seven Matrix

theorem balanced_pow (j : ℤ) : Balanced (crossGen^j) := by
  induction j using Int.induction_on with
  | zero => simp [Balanced,D_one,V_one]
  | succ n ih => rw [zpow_add_one]; exact ih.mul cross_balanced
  | pred n ih => rw [zpow_sub_one]; exact ih.mul cross_balanced.inv

theorem axis_Q (k : ℤ) : Q (axisGen^k) = J0 k * J0 k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q,axis_matrix,diagonalStep,J0,mom_t,m_two,Matrix.mul_apply,Fin.sum_univ_three,pow_two]

theorem gen_Q (j k : ℤ) :
    Q (generator j k) = D (generator j k) * D (generator j k) +
      (lastCoord * D (generator j k) - D (generator j k) * lastCoord) := by
  let x := crossGen ^ j
  let g := generator j k
  have he : x*g = axisGen^k*x := by
    unfold g generator x
    rw [← mul_assoc,← mul_assoc,← zpow_add,add_neg_cancel,zpow_zero,one_mul]
  have hv : V g = 1 := gen_value j k
  have hs : V x * D g = J0 k * V x := by
    have e := congrArg D he
    rw [D_mul,D_mul,hv,mul_one,axis_value,one_mul,axis_slope,add_comm _ (D x)] at e
    exact add_left_cancel e
  have hq := congrArg Q he
  rw [Q_mul,Q_mul,hv,mul_one,axis_Q,axis_value,axis_slope,one_mul,← smul_mul_assoc,
    ← mul_smul_comm,show (2:ℕ) • D x = _ from balanced_pow j,sub_mul,mul_sub] at hq
  have hc : J0 k * lastCoord = lastCoord * J0 k := by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [J0,lastCoord,Matrix.mul_apply,Fin.sum_univ_three]
  change Q g = _
  apply_fun (V x * ·) using (show Function.Injective (V x * ·) from by
    have hi : V x⁻¹ * V x = 1 := by rw [← V_mul,inv_mul_cancel,V_one]
    intro A B e; simpa only [← mul_assoc,hi,one_mul] using congrArg (V x⁻¹ * ·) e)
  dsimp only
  change _ = V x * (D g * D g + (lastCoord * D g - D g * lastCoord))
  rw [mul_add,mul_sub,← mul_assoc,← mul_assoc (V x) (D g),hs,mul_assoc (J0 k),hs]
  rw [mul_assoc lastCoord,hs,mul_assoc (V x),mul_assoc (J0 k) (J0 k),
    ← mul_assoc (J0 k) lastCoord,hc,mul_assoc lastCoord,← mul_assoc (J0 k) (V x)] at hq
  rw [← add_left_cancel_iff (a := Q x + (lastCoord * (J0 k * V x) - V x * (lastCoord * D g))),
    hq]
  abel

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
