import Proofs.CompassAnchor
import Proofs.CompassOppositeSlots

/-! If two corner zeros differ by insertions of six-letter blocks,
their entire first columns differ by a prescribed scalar. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def firstCol (w : List Bool) : PM := pencil w * pick

theorem firstCol_zero (w : List Bool) : firstCol w 0 0 = pencil w 0 0 := by
  simp [firstCol,pick,Matrix.mul_apply,Fin.sum_univ_three]

variable {w r : List Bool} {i j : ℕ}

theorem scale_phase {a b : ℕ} (h : (-1 : ℤ)^w.length = (-1 : ℤ)^r.length)
    (he : a + 6*i = b + 6*j) : scale6 i * phase w a = scale6 j * phase r b := by
  rw [scale6,scale6,phase,phase,h,mul_comm (X^(6*i)),mul_comm (X^(6*j)),
    mul_assoc,mul_assoc,← pow_add,← pow_add,he]

private theorem column_of_plane (hw : pencil w 0 0 = 0) (hr : pencil r 0 0 = 0)
    (hu : scale6 i * planeSum w = scale6 j * planeSum r)
    (hv : scale6 i * planeTwist w = scale6 j * planeTwist r) :
    scale6 i • firstCol w = scale6 j • firstCol r := by
  simp only [planeSum,planeTwist,hw,hr,mul_zero,add_zero] at hu hv
  have hn : (X-1 : ℤ[X]) ≠ 0 := by intro h; simpa using congrArg (eval (0 : ℤ)) h
  have he : scale6 i * pencil w 2 0 = scale6 j * pencil r 2 0 := by
    apply mul_left_cancel₀ hn
    linear_combination hv - hu
  have hf : scale6 i * pencil w 1 0 = scale6 j * pencil r 1 0 := by
    linear_combination hu - he
  apply Matrix.ext
  intro k t
  fin_cases t <;> simp [firstCol,pick,Matrix.mul_apply,Fin.sum_univ_three]
  fin_cases k <;> simp [hw,hr,he,hf]

theorem corner_shifted (hw : pencil w 0 0 = 0) (hr : pencil r 0 0 = 0)
    (hc : coord w 0 = coord r 0) (hd : coord w 2 = coord r 2)
    (hm : moment w + 6*i = moment r + 6*j) (ht : residue w = residue r)
    (hs : (-1 : ℤ)^w.length = (-1 : ℤ)^r.length) :
    w.length + w.count true + 18*i = r.length + r.count true + 18*j ∧
    scale6 i • firstCol w = scale6 j • firstCol r := by
  have he : moment (anchored w) + 6*i = moment (anchored r) + 6*j := by
    unfold anchored
    rw [hc]
    split
    · rw [moment_q,moment_q]; omega
    · exact hm
  have h₁ := corner_moment hw
  have h₂ := corner_moment hr
  rw [hc] at h₁
  have hv : w.length + w.count true + 18*i = r.length + r.count true + 18*j := by omega
  have hx : pos w 2 = pos r 2 := by
    have := corner_endpoint hw
    have := corner_endpoint hr
    unfold deltaPos at *
    omega
  obtain ⟨ua,va⟩ := corner_phases hw
  obtain ⟨ub,vb⟩ := corner_phases hr
  obtain ⟨_,_,ha⟩ := corner_indices hw ua va
  obtain ⟨_,_,hb⟩ := corner_indices hr ub vb
  have hc₁ := (phase_center hw ua va).2
  have hc₂ := (phase_center hr ub vb).2
  unfold residue at ht
  refine ⟨hv,column_of_plane hw hr ?_ ?_⟩
  · rw [ua,ub]
    exact scale_phase hs (by omega)
  · rw [va,vb]
    exact scale_phase hs (by omega)

end
end Burau4.Compass
