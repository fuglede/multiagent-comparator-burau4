import Proofs.CompassMatchSpecialize

/-! Three returns in a common direction require one of two pairings of the four fixed words. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section


namespace Frame

def paired (f : Frame) :=
  (sends f.z true (!f.g) ∧ sends f.v f.g (!f.g)) ∨
    (sends f.u (!f.g) true ∧ sends f.w (!f.g) f.g)

variable {f : Frame} {a b c i j : ℕ}

theorem pairs (hs : f.silent) (hn : f.equalNorm) : f.paired := by
  obtain ⟨hr,ht,hl,hu⟩ := f.silent_cells hs
  have ha := mul_right_cancel₀ base_ne ((hr.symm.trans (hn true)).trans hu)
  have hb := mul_right_cancel₀ base_ne ((hl.symm.trans (hn false).symm).trans ht)
  rcases extreme hs hn with hx|hy
  · left
    refine ⟨(sends_iff _ _ _).mpr ((off_iff (norm_word _) _ _).mpr hx),
      (sends_pull _ _ _).mpr ?_⟩
    rw [hx,sub_self,mul_zero] at hb
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left (pull_good _ _ _).ne)).symm
  · right
    refine ⟨(sends_pull _ _ _).mpr hy,
      (sends_iff _ _ _).mpr ((off_iff (norm_word _) _ _).mpr ?_)⟩
    rw [hy,sub_self,mul_zero] at ha
    exact (sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left (path_good _ _ _).ne)).symm

theorem three_pairs (hi : 0 < i) (hj : i < j)
    (h : f.returns a b c 0) (h₁ : f.returns a b c i) (h₂ : f.returns a b c j) :
    f.paired := by
  obtain ⟨_,he⟩ := identities (interpolate hi hj h h₁ h₂)
  exact (cells_of_id he).elim pairs

end Frame

variable {u : List Bool} {d e : Bool}

theorem sends.part_eq (h : sends u d e) (j : Bool) :
    part e j * pencil u = pencil u * part d j := by
  cases j <;> simp [part,sub_mul,mul_sub,show OpenSlot.axis e * pencil u =
    pencil u * OpenSlot.axis d from h]

theorem sends.cancel (h : sends u (!d) d) (k : ℕ) :
    pencil (run d k) * pencil u * pencil (run (!d) k) = lift (6*k) (pencil u) := by
  apply parts_ext d
  intro j
  rw [← mul_assoc,← mul_assoc,run_part,right_lift,right_lift,h.part_eq,
    mul_assoc,run_part,left_lift,lift_swap,left_lift,h.part_eq]
  rw [show cost d j (6*k) + cost (!d) j (6*k) = 6*k by cases d <;> cases j <;> simp [cost]]

end
end Burau4.Compass.Match
