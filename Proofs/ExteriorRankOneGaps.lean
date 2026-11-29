module

public import Proofs.ExteriorUnitPadding
import Mathlib.Tactic.Ring

public section

/-! The residual jets of interior rank-one stages in a negative run. -/

namespace Burau4.ExteriorSquareRuns

/-- The residual jet of an extra weight after taking out its first factor of t. -/
@[expose] def ResidualJet.weightStep (v : ResidualJet) (a : ℤ) : ResidualJet :=
  ⟨v.y₀, v.y₁ + a * v.y₀, 0, -v.w₀⟩

theorem ResidualJet.area_unitStep (v : ResidualJet) :
    v.unitStep.area = -(v.y₀ ^ 2) - 2 * v.y₀ * v.w₀ := by
  simp [ResidualJet.area, ResidualJet.unitStep]
  ring

theorem ResidualJet.area_weightStep (v : ResidualJet) (a : ℤ) :
    (v.weightStep a).area = -2 * v.y₀ * v.w₀ := by
  simp [ResidualJet.area, ResidualJet.weightStep]
  ring

theorem ResidualJet.area_square_triple (v : ResidualJet) :
    v.step.step.step.area = v.area + 2 * (v.y₀ ^ 2 + v.y₀ * v.w₀ + v.w₀ ^ 2) := by
  rw [v.step.step.area_step, v.step.area_step, v.area_step]
  simp [ResidualJet.step]
  ring

private theorem sign_sq (m : ℕ) : ((-1 : ℤ)^m)^2 = 1 := by
  rw [← pow_mul, Nat.mul_comm m 2, pow_mul, show (-1 : ℤ)^2 = 1 by decide, one_pow]

private theorem area_run_triples_axis (v : ResidualJet) (m : ℕ)
    (h : v.y₀ = 0 ∨ v.w₀ = 0) :
    (v.run (3 * m)).area = v.area + 2 * (m : ℤ) * (v.y₀ ^ 2 + v.w₀ ^ 2) := by
  induction m with
  | zero => simp [ResidualJet.run]
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 3 by omega]
    change ((v.run (3 * m)).step.step.step).area = _
    have ⟨hy, hw⟩ := v.run_three_mul_constants m
    rw [ResidualJet.area_square_triple, ih, hy, hw]
    rcases h with hy₀ | hw₀
    · simp [hy₀, mul_pow, sign_sq]; ring
    · simp [hw₀, mul_pow, sign_sq]; ring

private theorem unit_triples_constants (v : ResidualJet) (m : ℕ) :
    (v.unitStep.run (3 * m)).y₀ = 0 ∧
    (v.unitStep.run (3 * m)).w₀ = (-1 : ℤ)^m * v.y₀ := by
  simpa [ResidualJet.unitStep] using v.unitStep.run_three_mul_constants m

theorem ResidualJet.area_squares_after_unit (v : ResidualJet) (m r : ℕ) (hr : r < 3) :
    (v.unitStep.run (3 * m + r)).area =
      (2 * (m : ℤ) + (r : ℤ) - 1) * v.y₀ ^ 2 - 2 * v.y₀ * v.w₀ := by
  let u := v.unitStep.run (3 * m)
  have ⟨hy, hw⟩ := unit_triples_constants v m
  have ha : u.area = (2 * (m : ℤ) - 1) * v.y₀ ^ 2 - 2 * v.y₀ * v.w₀ := by
    rw [area_run_triples_axis v.unitStep m (Or.inl rfl), v.area_unitStep]
    simp [ResidualJet.unitStep]
    ring
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · simpa using ha
  · change u.step.area = _
    rw [u.area_step, ha]
    simp [show u.y₀ = 0 from hy, show u.w₀ = _ from hw, mul_pow, sign_sq]
    ring
  · change u.step.step.area = _
    rw [u.step.area_step, u.area_step, ha]
    simp [ResidualJet.step, show u.y₀ = 0 from hy, show u.w₀ = _ from hw, mul_pow, sign_sq]
    ring

theorem ResidualJet.area_squares_after_weight (v : ResidualJet) (a : ℤ) (m r : ℕ)
    (hr : r < 3) :
    ((v.weightStep a).run (3 * m + r)).area =
      (2 * (m : ℤ) + (if r = 0 then 0 else 1)) * v.y₀ ^ 2 - 2 * v.y₀ * v.w₀ := by
  let u := (v.weightStep a).run (3 * m)
  have hy : u.y₀ = (-1 : ℤ)^m * v.y₀ := ((v.weightStep a).run_three_mul_constants m).1
  have hw : u.w₀ = 0 := by
    change ((v.weightStep a).run (3 * m)).w₀ = 0
    rw [((v.weightStep a).run_three_mul_constants m).2]
    simp [ResidualJet.weightStep]
  have ha : u.area = 2 * (m : ℤ) * v.y₀ ^ 2 - 2 * v.y₀ * v.w₀ := by
    rw [area_run_triples_axis (v.weightStep a) m (Or.inr rfl), v.area_weightStep]
    simp [ResidualJet.weightStep]
    ring
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · simpa using ha
  · change u.step.area = _
    rw [u.area_step, ha]
    simp [hy, hw, mul_pow, sign_sq]
    ring
  · change u.step.step.area = _
    rw [u.step.area_step, u.area_step, ha]
    simp [ResidualJet.step, hy, hw, mul_pow, sign_sq]
    ring

/-- A pair of unit turns around a square run of length two modulo three. -/
theorem ResidualJet.unitPair_two (v : ResidualJet) (m : ℕ) :
    let u := (v.unitStep.run (3 * m + 2)).unitStep
    u.area = v.y₀ ^ 2 ∧ u.y₀ = 0 ∧ u.w₀ = (-1 : ℤ)^m * v.y₀ := by
  let z := v.unitStep.run (3 * m)
  change z.step.step.unitStep.area = _ ∧ _ = _ ∧ _ = _
  have ⟨hy, hw⟩ := unit_triples_constants v m
  have hz : z.step.step.y₀ = (-1 : ℤ)^m * v.y₀ := by
    simp [ResidualJet.step, show z.y₀ = 0 from hy, show z.w₀ = _ from hw]
  have hop : z.step.step.y₀ + z.step.step.w₀ = 0 := by
    simp [ResidualJet.step, show z.y₀ = 0 from hy]
  refine ⟨?_, rfl, hz⟩
  rw [ResidualJet.area_unitStep_of_opposite _ hop, hz, mul_pow, sign_sq, one_mul]

/-- The residue-one pair recovers its area after one further square. -/
theorem ResidualJet.unitPair_one_then_square (v : ResidualJet) (m : ℕ) :
    let u := (v.unitStep.run (3 * m + 1)).unitStep.step
    u.area = 0 ∧ u.y₀ = (-1 : ℤ)^m * v.y₀ ∧ u.w₀ = 0 := by
  let z := v.unitStep.run (3 * m)
  change z.step.unitStep.step.area = _ ∧ _ = _ ∧ _ = _
  have ⟨hy, hw⟩ := unit_triples_constants v m
  refine ⟨?_, ?_, rfl⟩
  · rw [ResidualJet.area_step, ResidualJet.area_unitStep]
    simp [ResidualJet.unitStep, ResidualJet.step, show z.y₀ = 0 from hy]
  · change z.step.unitStep.step.y₀ = _
    simp [ResidualJet.step, ResidualJet.unitStep, show z.y₀ = 0 from hy, show z.w₀ = _ from hw]

/-- A residue-two unit pair and four squares recover area for a vertical input. -/
theorem ResidualJet.four_square_recovery (v u : ResidualJet) (m : ℕ)
    (hy : v.y₀ = 0) (hw : v.w₀ ≠ 0) (ha : 0 ≤ v.area)
    (huy : u.y₀ = v.w₀) (huw : u.w₀ = v.y₁ - v.w₀) :
    let z := ((u.run (3 * m + 2)).unitStep).run 4
    z.area = v.area + (2 * v.y₁ - v.w₀)^2 ∧ z.y₀ ≠ 0 ∧ z.w₀ = 0 := by
  let z := u.run (3 * m + 2)
  have ⟨h₁, h₂⟩ := u.run_three_mul_constants m
  have hyz : z.y₀ = (-1 : ℤ)^m * (v.y₁ - v.w₀) := by
    change (u.run (3 * m)).step.step.y₀ = _
    simp [ResidualJet.step, h₁, h₂, huw]
  have hwz : z.w₀ = -((-1 : ℤ)^m * v.y₁) := by
    change (u.run (3 * m)).step.step.w₀ = _
    simp [ResidualJet.step, h₁, h₂, huy, huw]
    ring
  change (z.unitStep.run 4).area = _ ∧ (z.unitStep.run 4).y₀ ≠ 0 ∧ (z.unitStep.run 4).w₀ = 0
  have ⟨h₃, h₄⟩ := unit_triples_constants z 1
  change (z.unitStep.run (3 * 1 + 1)).area = _ ∧
    (z.unitStep.run (3 * 1)).step.y₀ ≠ 0 ∧ (z.unitStep.run (3 * 1)).step.w₀ = 0
  refine ⟨?_, ?_, ?_⟩
  · rw [z.area_squares_after_unit 1 1 (by decide), hyz, hwz]
    calc
      _ = ((-1 : ℤ)^m)^2 * (2 * (v.y₁ - v.w₀) * (2 * v.y₁ - v.w₀)) := by ring
      _ = _ := by rw [sign_sq, one_mul]; simp [ResidualJet.area, hy]; ring
  · simp only [ResidualJet.step, h₃, h₄, zero_add, pow_one, hyz]
    exact mul_ne_zero (by decide)
      (mul_ne_zero (pow_ne_zero _ (by decide)) (v.recovery_ne_zero_of_area hy hw ha))
  · simp [ResidualJet.step, h₃]

end Burau4.ExteriorSquareRuns
