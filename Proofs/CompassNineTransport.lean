import Proofs.CompassNineJet

/-! The dual row transports the old derivative. Its pairing with
the derivative of the step gives the new integer cost. -/
namespace Burau4.Compass.Nine
noncomputable section

theorem tr_add (x y : K) : tr (x+y) = tr x + tr y := by
  simp [tr]
  ring

theorem inner_add (f u v : V) : inner f (u+v) = inner f u + inner f v := by
  simp [inner]
  ring

theorem inner_scale (f v : V) (x : K) :
    inner f (scale x v) = x * inner f v := by
  unfold inner scale
  dsimp only
  ring

theorem scale_inner (f v : V) (x : K) :
    inner (scale x f) v = x * inner f v := by
  unfold inner scale
  dsimp only
  ring

theorem inner_act (f v : V) (d : Bool) :
    inner f (act d v) = inner (pull d f) v := by
  cases d <;> simp [inner,act,pull] <;> ring

theorem change_scale (d : Bool) (x : K) (v : V) :
    changeCol d (scale x v) = scale x (changeCol d v) := by
  cases d <;> simp [changeCol,scale] <;> constructor <;> ring

theorem act_scale (d : Bool) (x : K) (v : V) :
    act d (scale x v) = scale x (act d v) := by
  cases d <;> simp [act,scale] <;> constructor <;> ring

theorem scale_scale (x y : K) (v : V) : scale x (scale y v) = scale (x*y) v := by
  simp [scale,mul_assoc]

theorem transport (d : Bool) (i : I) (x y : K) (v : V) (h : x*y = 1) :
    tr ((y*invFactor d i) * inner (row (move d i))
      (act d v + changeCol d (scale x (rep i)))) =
      tr (y * inner (row i) v) + cost d i := by
  obtain ⟨hf,_,hr,hc⟩ := table d i
  rw [inner_add,inner_act,hr,scale_inner,change_scale,inner_scale,mul_add,tr_add,← hc]
  congr 1
  · congr 1
    rw [← mul_assoc, mul_assoc y, mul_comm (invFactor d i),hf,mul_one]
  · congr 1
    rw [← mul_assoc,mul_right_comm y,mul_comm y,h,one_mul]

theorem orbit (w : List Bool) :
    ∃ x y : K, x*y = 1 ∧ base w = scale x (rep (state w)) ∧
      tr (y * inner (row (state w)) (diff w)) = tr (inner (row 0) (diff [])) + total w := by
  induction w with
  | nil => exact ⟨1,1,by simp,by simp [base_nil,scale,state],by simp [total,state]⟩
  | cons d w ih =>
    obtain ⟨x,y,h,he,ht⟩ := ih
    obtain ⟨hf,ha,_,_⟩ := table d (state w)
    refine ⟨x*factor d (state w),y*invFactor d (state w),?_,?_,?_⟩
    · rw [mul_mul_mul_comm,h,hf,one_mul]
    · rw [base_cons,he,act_scale,ha,scale_scale,state]
    · rw [state,diff_cons,he,transport _ _ _ _ _ h,ht,total,add_assoc]

end
end Burau4.Compass.Nine
