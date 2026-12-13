import Proofs.CompassPivotProgram

/-! Degree and order bounds from any finite pivot program. Savings can be certified without multiplying matrices. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section


variable {w v : List Bool}

theorem unit_low (w : List Bool) : (unit w).natTrailingDegree = w.count false := by
  rw [unit,phase,natTrailingDegree_mul (by simp) (pow_ne_zero _ X_ne_zero),
    natTrailingDegree_C,natTrailingDegree_X_pow,zero_add]

theorem Share.extrema (h : Share w v) :
    v.count false + (link w).natTrailingDegree = w.count false + (link v).natTrailingDegree ∧
    v.count false + (link w).natDegree = w.count false + (link v).natDegree := by
  have hw : link w ≠ 0 := bridge_left_ne _ _
  have hv : link v ≠ 0 := bridge_left_ne _ _
  constructor
  · have he := congrArg natTrailingDegree h.link_eq
    rwa [natTrailingDegree_mul (unit_ne _) hw,natTrailingDegree_mul (unit_ne _) hv,
      unit_low,unit_low] at he
  · have he := congrArg natDegree h.link_eq
    rwa [natDegree_mul (unit_ne _) hw,natDegree_mul (unit_ne _) hv,unit,unit,
      phase_degree,phase_degree] at he

theorem Share.bounds (h : Share w v) :
    w.count false ≤ v.count false + (link w).natTrailingDegree ∧
    (link w).natDegree ≤ w.count false + v.count true + 2 := by
  have := h.extrema
  have := counts v
  have : (link v).natDegree ≤ v.length + 2 := bridge_degree _ _ _
  omega

theorem degree_limits (l r : List Op) (w : List Bool) :
    (link w).natDegree - (link w).natTrailingDegree ≤
      (play l w).count true + (play r w).count false + 2 := by
  have := (play_share l w).bounds
  have := (play_share r w).bounds
  omega

theorem Share.phase_shift (h : Share w v) {a b : ℕ}
    (hu : link w = phase w a * disc) (hv : link v = phase v b * disc) :
    a + v.count false = b + w.count false := by
  have he := h.jet_eq
  rw [OpenSlot.link_phase_index hu,OpenSlot.link_phase_index hv] at he
  omega

theorem shift_limits {w : List Bool} {a : ℕ} (h : link w = phase w a * disc)
    (hq : false ∈ w) (l : List Op) :
    let v := play l w
    let q := v.count false
    8 ≤ q ∧ 19 ≤ v.length ∧ w.count false ≤ a+q ∧ a ≤ w.count false + v.count true ∧
      3 * (a + 2*q) ≤ q^2 + 3 * w.count false := by
  have hs := play_share l w
  have hv := hs.returns.mp ((OpenSlot.carries_iff_phase _).mpr ⟨a,h⟩)
  have he := hs.letter.mpr hq
  obtain ⟨b,hb⟩ := (OpenSlot.carries_iff_phase _).mp hv
  have := Nine.return_eight hv he
  have := (hv.seven he).2
  have := hv.phase_bound hb
  have := hs.phase_shift h hb
  have hd := OpenSlot.link_degree hb
  rw [phase_degree] at hd
  have := counts (play l w)
  dsimp only
  omega

end
end Burau4.Compass.Pivot
