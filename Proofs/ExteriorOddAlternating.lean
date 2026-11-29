module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

public section

/-! The leading plane for alternating adjacent positive magnitudes. -/

namespace Burau4.ExteriorOddAlternating

@[expose] def plane (σ : ℤ) (u v : ℤ) : ℤ × ℤ × ℤ := (-σ*v, u, v)

@[expose] def transfer (e : ℤ) (u v : ℤ) : ℤ × ℤ := (u-e*v, u)

@[expose] def leading (σ e x u v : ℤ) : ℤ × ℤ × ℤ :=
  plane σ (σ*x + u + (1-e)*v) u

theorem leading_on_plane (σ e u v : ℤ) (hs : σ*σ = 1) :
    leading σ e (-σ*v) u v = plane σ (transfer e u v).1 (transfer e u v).2 := by
  change plane σ (σ*(-σ*v) + u + (1-e)*v) u = plane σ (u-e*v) u
  apply congrArg (fun value : ℤ => plane σ value u)
  calc
    σ * (-σ*v) + u + (1-e)*v = -(σ*σ)*v + u + (1-e)*v := by ring
    _ = u-e*v := by rw [hs]; ring

/-- The first factor supplies the whole plane, including when its
restriction to the plane is a rank-one reset. -/
theorem leading_covers_plane (σ e u v : ℤ) (hs : σ*σ = 1) :
    leading σ e (σ*(u-v)) v 0 = plane σ u v := by
  simp [leading, plane, ← mul_assoc, hs]

theorem rotation_three (u v : ℤ) :
    let first := transfer 1 u v
    let second := transfer 1 first.1 first.2
    transfer 1 second.1 second.2 = (-u, -v) := by
  simp [transfer]
  ring

theorem reset_followed_by_rotation (u : ℤ) :
    transfer 0 (transfer 1 u u).1 (transfer 1 u u).2 = (0, 0) := by
  simp [transfer]

/-- In coordinates `(U,V-U)` the upper row of a reset is `(1,0)`
and its first lower row is `(-1,-1)`. A single rotation gives
equal off-diagonal coefficients for the rescaled group. -/
theorem odd_gap_swap (u w : ℤ) :
    let rot := transfer 1 u (u+w)
    let resetUpper := rot.1
    let resetLower := -(rot.1+(rot.2-rot.1))
    (resetUpper, resetLower) = (-w, -u) := by
  simp [transfer]

end Burau4.ExteriorOddAlternating
