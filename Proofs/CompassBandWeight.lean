import Proofs.CompassSignalCriterion

/-! Recover the first height moment of the signed squares from the third row. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven

def weighted : Walk → ℤ
  | [] => 0
  | (_,true)::w => weighted w + energy w
  | (i,false)::w => weighted w - energy ((i,false)::w)

theorem z_step {X : M} {s : Counts} (h : Low X s) (i : ℤ) :
    read 2 (forward i * X) 2 =
      read 2 X 2 + sideSum X - 2 + 2*i^2 - 16*i*s.b := by
  obtain ⟨_,_,c⟩ := probe_forward i X
  unfold Low read at h
  obtain ⟨u,_,w,r,_,t⟩ := h
  simp only [sideSum,read,c,map_add,second_mul,massP,slopeP,bendP,mom_t,u,w,r,t]
  ring

def Correct (X : M) (s : Counts) (n E k : ℤ) : Prop :=
  read 2 X 2 = 6*E + 12*k - 4*(s.a+2*s.b)^2 - 2*n^2

theorem correct_iff {X : M} {s : Counts} {n E : ℤ}
    (h : Low X s) (hm : Measures X s n E) (i k : ℤ) :
    Correct (forward i * X) (up i s) (n+1) (E + (i+2*s.a)^2) (k+E) ↔
    Correct X s n E k := by
  simp only [Correct,z_step h i,hm.2,up]
  constructor <;> intro he <;> linear_combination he

theorem correct_run (w : Walk) :
    Correct (run w) (count w) (heightSum w) (energy w) (weighted w) := by
  induction w with
  | nil => simp [run,count,Signal.start,heightSum,energy,weighted,Correct,read,probe,m_two]
  | cons p w ih =>
    obtain ⟨i,_|_⟩ := p
    · apply (correct_iff (low_run _) (measures_run _) i _).mp
      rw [undo,count,up_down,heightSum,sub_add_cancel,weighted,sub_add_cancel,energy]
      have he : i+2*(down i (count w)).a = -i+2*(count w).a := by simp [down]; ring
      rw [he,sub_add_cancel]
      exact ih
    · rw [run,count,heightSum,energy,weighted,correct_iff (low_run w) (measures_run w)]
      exact ih

theorem equal_weighted {u v : Walk} (h : run u = run v) : weighted u = weighted v := by
  have he := correct_run u
  have ht := correct_run v
  unfold Correct at he ht
  rw [h,equal_height h,equal_count h,equal_energy h,ht] at he
  omega

theorem zero_weighted {w : Walk} (h : run w = 1) : weighted w = 0 :=
  equal_weighted (v := []) h

end
end Burau4.Compass.Signal.Band
