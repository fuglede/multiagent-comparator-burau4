import Proofs.CompassPhaseScan
import Proofs.CompassPairs

/-! The two moment recurrences have a common signed area correction.
Their difference is determined by the two endpoint positions. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def deltaPos (w : List Bool) (i : Fin 3) := pos w i - coord w i

theorem deltaPos_p (w : List Bool) :
    (deltaPos (true::w) 0,deltaPos (true::w) 1,deltaPos (true::w) 2) =
      (-deltaPos w 2,-deltaPos w 0,-deltaPos w 1) := by
  obtain ⟨ha,hb,hc⟩ := Prod.mk.inj (coord_p w) |>.imp_right Prod.mk.inj
  obtain ⟨hd,he,hf⟩ := Prod.mk.inj (pos_p w) |>.imp_right Prod.mk.inj
  simp [deltaPos,ha,hb,hc,hd,he,hf]
  omega

theorem deltaPos_q (w : List Bool) :
    (deltaPos (false::w) 0,deltaPos (false::w) 1,deltaPos (false::w) 2) =
      (-deltaPos w 1,-deltaPos w 2,-deltaPos w 0) := by
  obtain ⟨ha,hb,hc⟩ := Prod.mk.inj (coord_q w) |>.imp_right Prod.mk.inj
  obtain ⟨hd,he,hf⟩ := Prod.mk.inj (pos_q w) |>.imp_right Prod.mk.inj
  simp [deltaPos,ha,hb,hc,hd,he,hf]
  omega

theorem deltaPos_sum (w : List Bool) : deltaPos w 0 + deltaPos w 1 + deltaPos w 2 = 0 := by
  unfold deltaPos
  linarith [pos_sum w,coord_sum w]

theorem deltaPos_small (w : List Bool) :
    |deltaPos w 0| ≤ 1 ∧ |deltaPos w 1| ≤ 1 ∧ |deltaPos w 2| ≤ 1 := by
  induction w with
  | nil => norm_num [deltaPos,coord,pos,show pencil [] = 1 from rfl,projector]
  | cons d w ih =>
    cases d
    · obtain ⟨ha,hb,hc⟩ := Prod.mk.inj (deltaPos_q w) |>.imp_right Prod.mk.inj
      simp only [ha,hb,hc,abs_neg]
      tauto
    · obtain ⟨ha,hb,hc⟩ := Prod.mk.inj (deltaPos_p w) |>.imp_right Prod.mk.inj
      simp only [ha,hb,hc,abs_neg]
      tauto

theorem moment_area (w : List Bool) :
    2*(indexB w - moment w + 1) =
      deltaPos w 1 * (coord w 0 - 1) - deltaPos w 0 * (coord w 1 + 1) := by
  induction w with
  | nil =>
    have he := congrArg (fun s => s.2.2.2) (scanMoment_spec [])
    simp [scanMoment] at he
    norm_num [indexB,deltaPos,coord,pos,← he,bridge,edge,show pencil [] = 1 from rfl,projector]
  | cons d w ih =>
    have hz : pos w 2 = deltaPos w 2 + coord w 2 := by simp [deltaPos]
    have hc : coord w 2 = 1 - coord w 0 - coord w 1 := by linarith [coord_sum w]
    have ho : deltaPos w 2 = -deltaPos w 0 - deltaPos w 1 := by linarith [deltaPos_sum w]
    cases d
    · obtain ⟨ha,hb,_⟩ := Prod.mk.inj (deltaPos_q w) |>.imp_right Prod.mk.inj
      obtain ⟨hd,he,_⟩ := Prod.mk.inj (coord_q w) |>.imp_right Prod.mk.inj
      rw [ha,hb,hd,he,indexB_q,moment_q,hz,hc,ho]
      linear_combination ih
    · obtain ⟨ha,hb,_⟩ := Prod.mk.inj (deltaPos_p w) |>.imp_right Prod.mk.inj
      obtain ⟨hd,he,_⟩ := Prod.mk.inj (coord_p w) |>.imp_right Prod.mk.inj
      rw [ha,hb,hd,he,indexB_p,moment_p,hc,ho]
      linear_combination ih

end
end Burau4.Compass
