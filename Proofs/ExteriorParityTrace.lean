module

public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Ring.Int.Defs

public section

/-! Coefficient orders and signs for the two-mode trace reduction. -/

namespace Burau4.ExteriorParityTrace

inductive Mode where
  | first | second | third
  deriving DecidableEq

@[expose] def Mode.lower : Mode → Mode
  | .third => .second
  | .first => .first
  | .second => .second

/-- Entry orders of the positive turn with extra weight (a). -/
@[expose] def positiveOrder (a : ℕ) : Mode → Mode → ℕ
  | .first, .first => 0
  | .first, .second => 1
  | .first, .third => 3
  | .second, .first => a + 1
  | .second, .second => a + 2
  | .second, .third => a + 3
  | .third, .first => 2 * a + 3
  | .third, .second => 2 * a + 3
  | .third, .third => 2 * a + 4

theorem positiveOrder_lower_le (a : ℕ) (i j : Mode) :
    positiveOrder a i.lower j.lower ≤ positiveOrder a i j := by
  cases i <;> cases j <;> simp [Mode.lower, positiveOrder] <;> omega

theorem positiveOrder_lower_lt (a : ℕ) (i j : Mode)
    (h : i = .third ∨ j = .third) :
    positiveOrder a i.lower j.lower < positiveOrder a i j := by
  cases i <;> cases j <;> simp_all [Mode.lower, positiveOrder] <;> omega

/-- Entry order bounds for the positive unit combined with its following run. -/
@[expose] def unitOrderBound (a : ℕ) : Mode → Mode → ℕ
  | .first, .first => 0
  | .first, .second => 1
  | .first, .third => 2
  | .second, .first => a + 1
  | .second, .second => a + 2
  | .second, .third => a + 2
  | .third, .first => 2 * a + 2
  | .third, .second => 2 * a + 3
  | .third, .third => 2 * a + 3

theorem unitOrderBound_lower_le (a : ℕ) (i j : Mode) :
    unitOrderBound a i.lower j.lower ≤ unitOrderBound a i j := by
  cases i <;> cases j <;> simp [Mode.lower, unitOrderBound] <;> omega

/-- Order bounds when the positive unit carries an even nonzero extra weight. -/
@[expose] def oddPositiveOrderBound (k a : ℕ) : Mode → Mode → ℕ
  | .first, .first => k
  | .first, .second => k + 1
  | .first, .third => k + 2
  | .second, .first => a
  | .second, .second => a + 1
  | .second, .third => a + 3
  | .third, .first => 2 * a + 1
  | .third, .second => 2 * a + 2
  | .third, .third => 2 * a + 4

theorem oddPositiveOrderBound_lower_le (k a : ℕ) (i j : Mode) :
    oddPositiveOrderBound k a i.lower j.lower ≤ oddPositiveOrderBound k a i j := by
  cases i <;> cases j <;> simp [Mode.lower, oddPositiveOrderBound] <;> omega

theorem odd_weight_cancels_negative_row (a : ℕ) :
    (-1 : ℤ)^(2 * a + 1) * (-1) = 1 := by
  rw [pow_add, pow_mul, show (-1 : ℤ)^2 = 1 by decide, one_pow]
  rfl

theorem even_weight_preserves_positive_row (a : ℕ) : (-1 : ℤ)^(2 * a) = 1 := by
  rw [pow_mul, show (-1 : ℤ)^2 = 1 by decide, one_pow]

theorem sum_positive_terms (coefficients : List ℤ)
    (h : ∀ c ∈ coefficients, 0 < c) (hne : coefficients ≠ []) :
    0 < coefficients.sum := by
  induction coefficients with
  | nil => exact (hne rfl).elim
  | cons c rest ih =>
    have hc := h c (by simp)
    rw [List.sum_cons]
    by_cases he : rest = []
    · simpa [he] using hc
    · have hr := ih (fun r hr => h r (List.mem_cons_of_mem _ hr)) he
      omega

/-- The total defect cost exceeds the sum of the adjacent allowances. -/
theorem strict_total_defect_cost (defects : List (ℤ × ℤ))
    (h : ∀ x ∈ defects, x.2 < x.1) (hne : defects ≠ []) :
    (defects.map Prod.snd).sum < (defects.map Prod.fst).sum := by
  induction defects with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
    have hx := h x (by simp)
    simp only [List.map_cons, List.sum_cons]
    by_cases he : xs = []
    · simpa [he] using hx
    · have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) he
      omega

end Burau4.ExteriorParityTrace
