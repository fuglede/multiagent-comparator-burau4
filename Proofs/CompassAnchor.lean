import Proofs.CompassArea

/-! At a zero the affine endpoint tells us whether to add one Q
before computing the two-sided moment. -/
namespace Burau4.Compass
noncomputable section

def residue (w : List Bool) := (w.length+w.count true)%3

variable {w : List Bool}

theorem corner_area (hz : pencil w 0 0 = 0) :
    2*(indexB w - moment w + 1) = coord w 0 - coord w 2 +
      (1-coord w 0)*pos w 2 := by
  have he := moment_area w
  have h0 : pos w 0 = 0 := by simp [pos,hz]
  have h1 : pos w 1 = 1-pos w 2 := by linarith [pos_sum w]
  have h2 : coord w 1 = 1-coord w 0-coord w 2 := by linarith [coord_sum w]
  simp only [deltaPos,h0,h1,h2] at he
  linear_combination he

theorem corner_center (hz : pencil w 0 0 = 0) :
    residue w ≠ 0 ∧
    3*(2*indexB w - pos w 2) = 2*((w.length : ℤ)+w.count true) + residue w := by
  obtain ⟨ha,hb⟩ := corner_phases hz
  obtain ⟨hn,hs⟩ := phase_center hz ha hb
  obtain ⟨_,hi,hp⟩ := corner_indices hz ha hb
  dsimp only [residue] at *
  omega

theorem corner_endpoint (hz : pencil w 0 0 = 0) :
    (coord w 0 = -1 ∧ deltaPos w 2 = 1 - (residue w : ℤ)) ∨
    (coord w 0 = 1 ∧ deltaPos w 2 = (residue w : ℤ) - 1) := by
  have h0 : pos w 0 = 0 := by simp [pos,hz]
  have hs := deltaPos_sum w
  have hh := deltaPos_small w
  obtain ⟨ha,_,hb⟩ := hist_coord w
  obtain ⟨hn,hc⟩ := corner_center hz
  have ht : residue w < 3 := Nat.mod_lt _ (by decide)
  dsimp only at ha hb
  simp only [deltaPos,h0,abs_le] at hs hh ⊢
  omega

def anchored (w : List Bool) := if coord w 0 = 1 then false::w else w

theorem corner_moment (hz : pencil w 0 0 = 0) :
    2*((w.length : ℤ)+w.count true) + 4*residue w =
      6*moment (anchored w) - (if coord w 0 = 1 then 0 else 6) := by
  have he := corner_area hz
  have hc := (corner_center hz).2
  unfold anchored
  rcases corner_endpoint hz with ⟨h0,h⟩|⟨h0,h⟩
  · simp [h0]
    rw [h0] at he
    unfold deltaPos at h
    linarith
  · simp [h0,moment_q]
    rw [h0] at he
    unfold deltaPos at h
    linarith

end
end Burau4.Compass
