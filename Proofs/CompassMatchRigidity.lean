import Proofs.CompassMatchCells

/-! If the two outer plane vectors miss the middle line and the projected norms match crosswise, some adjacent line must be transported exactly. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section


namespace Frame

variable {f : Frame}

theorem extreme (h : f.silent) (he : f.equalNorm) : f.x = delta ∨ f.y = delta := by
  obtain ⟨hr,hs,hl,ht⟩ := f.silent_cells h
  have ha := (hr.symm.trans (he true)).trans ht
  have hb := (hl.symm.trans (he false).symm).trans hs
  have hi := mul_right_cancel₀ base_ne ha
  have hj := mul_right_cancel₀ base_ne hb
  apply balance (x := f.x) (y := f.y) (p := f.p) (q := f.q)
    (path_good _ _ _) (pull_good _ _ _) (path_good _ _ _) (pull_good _ _ _)
  · linear_combination -hi
  · linear_combination -hj

theorem obstruction (h : f.silent) (he : f.equalNorm) : ¬ f.live := by
  obtain ⟨_,hs,_,ht⟩ := f.silent_cells h
  have hz : ∃ d, colNorm (part f.g false * f.right d) = 0 := by
    rcases extreme h he with ha|hb
    · exact ⟨false,by rw [hs,ha,sub_self,mul_zero,zero_mul]⟩
    · exact ⟨true,by rw [he true,Bool.not_true,ht,hb,sub_self,mul_zero,zero_mul]⟩
  obtain ⟨d,hd⟩ := hz
  exact fun hn => hn d (picked_zero (by simp only [right,mul_assoc,OpenSlot.right_pick]) hd)

def transport (f : Frame) :=
  part (!f.g) false * OpenSlot.rightSide f.z = 0 ∨
    part f.g false * (pencil f.w * OpenSlot.vec (!f.g)) = 0

theorem inactive (h : ¬ f.live) : f.transport := by
  unfold live at h
  push Not at h
  obtain ⟨d,hd⟩ := h
  cases d
  · left
    exact Cusp.miss_line (d := f.g) f.w (by rw [mul_assoc,OpenSlot.right_pick])
      (OpenSlot.off_read (!f.g) (OpenSlot.rightSide f.z)) hd
  · right
    have hu := OpenSlot.axis_pick (!f.g) (OpenSlot.rightSide f.z)
    rw [OpenSlot.right_pick] at hu
    rw [right,show part (!f.g) true = OpenSlot.axis (!f.g) from rfl,hu,
      mul_smul_comm,mul_smul_comm] at hd
    exact (smul_eq_zero.mp hd).resolve_left (OpenSlot.read_right _ _)

end Frame

end
end Burau4.Compass.Match
