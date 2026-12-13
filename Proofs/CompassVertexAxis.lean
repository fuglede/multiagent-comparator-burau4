import Proofs.CompassVertexTransport

/-! The image centralizer of the axis is cyclic and no element reverses the axis. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Matrix Seven

private theorem eq_zero {i j : ℤ} {u : R} (h : T i * u = u * T j) (hn : i ≠ j) : u = 0 := by
  by_contra he
  rw [mul_comm u] at h
  exact hn (T_inj (mul_right_cancel₀ he h))

private def weights : Fin 3 → ℤ := ![-1,1,0]

private theorem axes : X axisGen = diagonal (fun i => T (weights i)) ∧
    X axisGen⁻¹ = diagonal (fun i => T (-weights i)) := by
  constructor
  · rw [← zpow_one axisGen,axis_matrix,diagonalStep]
    congr 1; funext i; fin_cases i <;> simp [weights]
  · rw [← zpow_neg_one axisGen,axis_matrix,diagonalStep]
    congr 1; funext i; fin_cases i <;> simp [weights]

theorem centralizer {x : F2} (h : X axisGen * X x = X x * X axisGen) :
    ∃ k : ℤ, X x = X (axisGen ^ k) := by
  rw [axes.1] at h
  apply diagonal_axis (d := fun i => X x i i)
  apply Matrix.ext; intro i j
  by_cases e : i=j
  · subst j; rw [Matrix.diagonal_apply_eq]
  rw [Matrix.diagonal_apply_ne _ e]
  have he := congrArg (fun A : M => A i j) h
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal] at he
  exact eq_zero he ((show Function.Injective weights from by decide) |>.ne e)

theorem power_value (x : F2) : ∃ j, V x = powerB j := by
  induction x using FreeGroup.induction_on with
  | one => exact ⟨0,by rw [powerB,zpow_zero]⟩
  | of d =>
    cases d
    · exact ⟨0,by simpa [powerB,axisGen,V_one] using axis_value 1⟩
    · exact ⟨1,by rw [powerB,zpow_one]; rfl⟩
  | inv_of d _ =>
    cases d
    · exact ⟨0,by simpa [powerB,axisGen,V_one] using axis_value (-1)⟩
    · exact ⟨-1,by rw [powerB,zpow_neg_one]; rfl⟩
  | mul x y a b =>
    obtain ⟨i,u⟩ := a
    obtain ⟨j,v⟩ := b
    exact ⟨i+j,by rw [V_mul,u,v,powerB,powerB,powerB,zpow_add,V_mul]⟩



theorem no_reverse (x : F2) : X axisGen * X x ≠ X x * X axisGen⁻¹ := by
  intro h
  rw [axes.1,axes.2] at h
  have z (i j : Fin 3) (hn : weights i ≠ -weights j) : V x i j = 0 := by
    have e := congrArg (fun A : M => A i j) h
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal] at e
    change mom 0 (X x i j) = 0
    rw [eq_zero e hn,map_zero]
  obtain ⟨j,hj⟩ := power_value x
  have u := z 0 0 (by decide)
  have v := z 2 0 (by decide)
  have w := z 1 1 (by decide)
  have y := z 2 1 (by decide)
  rw [hj,(first_col j).1] at u
  rw [hj,(first_col j).2.2] at v
  have b := (bottom_row j).2.1
  rw [bottom,← hj,w,y] at b
  nlinarith
end
end Burau4.Compass.Signal.Band.Spectrum
