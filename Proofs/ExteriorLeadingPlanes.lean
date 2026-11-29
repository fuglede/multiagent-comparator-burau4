module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

public section

/-! Two-dimensional leading actions and the scalar at a rank-one transition. -/

namespace Burau4.ExteriorLeadingPlanes

/-- The action of a two-by-two integer matrix on a column. -/
@[expose] def pairAction (a b c d : ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (a * v.1 + b * v.2, c * v.1 + d * v.2)

theorem pairAction_adjugate (a b c d : ℤ) (v : ℤ × ℤ) :
    pairAction d (-b) (-c) a (pairAction a b c d v) =
      ((a * d - b * c) * v.1, (a * d - b * c) * v.2) := by
  apply Prod.ext <;> simp [pairAction] <;> ring

theorem pairAction_injective (a b c d : ℤ) (h : a * d - b * c = 1) :
    Function.Injective (pairAction a b c d) := by
  intro v w he
  have hh := congrArg (pairAction d (-b) (-c) a) he
  simpa only [pairAction_adjugate, h, one_mul, Prod.mk.eta] using hh

theorem exceptional_plane_one_injective :
    Function.Injective (pairAction 6 1 (-1) 0) :=
  pairAction_injective 6 1 (-1) 0 (by decide)

/-- A rank-one action from a column and a row covector. -/
@[expose] def rankOne (u row v : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * (row.1 * v.1 + row.2 * v.2), u.2 * (row.1 * v.1 + row.2 * v.2))

theorem rankOne_between (a b c d : ℤ) (u row v nextRow x : ℤ × ℤ) :
    rankOne v nextRow (pairAction a b c d (rankOne u row x)) =
      rankOne (rankOne v nextRow (pairAction a b c d u)) row x := by
  apply Prod.ext <;> simp [rankOne, pairAction] <;> ring

theorem negative_minimum_of_residual (scale order : ℤ)
    (hs : 0 < scale) (ho : 2 * order ≤ 3 * scale) :
    order - 2 * scale < 0 := by omega

end Burau4.ExteriorLeadingPlanes
