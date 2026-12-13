import Proofs.CompassSignalProbe

/-! The second derivative recovers a signed sum of squares. -/
namespace Burau4.Compass.Signal
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven

def energy : Walk → ℤ
  | [] => 0
  | (i,true)::l => energy l + (i+2*(count l).a)^2
  | (i,false)::l => energy l - (-i+2*(count l).a)^2

def total (X : M) := read 2 X 0 + read 2 X 1 + 4*read 2 X 2
def sideSum (X : M) := read 2 X 0 + 2*read 2 X 2

theorem m_two : mom 2 1 = 0 := by simpa using mom_t 2 0

theorem second_forward {X : M} {s : Counts} (h : Low X s) (i : ℤ) :
    total (forward i * X) = total X + 16*i^2+32*i*s.a ∧
    sideSum (forward i * X) = sideSum X + total X + 4*i^2-4-32*i*s.b := by
  obtain ⟨a,b,c⟩ := probe_forward i X
  unfold Low read at h
  obtain ⟨u,_,w,r,_,t⟩ := h
  simp only [total,sideSum,read,a,b,c,map_add,second_mul,(moments_mul _ _).1,
    (moments_mul _ _).2,map_neg,massP,slopeP,bendP,J,map_sub,m_zero,m_one,m_two,
    mom_t,u,w,r,t]
  constructor <;> ring

def Measures (X : M) (s : Counts) (n E : ℤ) : Prop :=
  total X = 16*s.a^2 ∧ sideSum X = -8*s.a^2-32*s.a*s.b+12*E-4*n

theorem measure_iff {X : M} {s : Counts} (h : Low X s) (i n E : ℤ) :
    Measures (forward i * X) (up i s) (n+1) (E + (i+2*s.a)^2) ↔ Measures X s n E := by
  obtain ⟨a,b⟩ := second_forward h i
  simp only [Measures,a,b,up]
  constructor
  · rintro ⟨u,v⟩
    constructor
    · linear_combination u
    · linear_combination v - u
  · rintro ⟨u,v⟩
    constructor
    · linear_combination u
    · linear_combination v + u

theorem measures_run (w : Walk) :
    Measures (run w) (count w) (heightSum w) (energy w) := by
  induction w with
  | nil => simp [run,count,start,heightSum,energy,Measures,total,sideSum,read,probe,m_two]
  | cons p w ih =>
    obtain ⟨i,_|_⟩ := p
    · apply (measure_iff (low_run _) i _ _).mp
      rw [undo,count,up_down,heightSum,sub_add_cancel,energy]
      have he : i+2*(down i (count w)).a = -i+2*(count w).a := by simp [down]; ring
      rw [he,sub_add_cancel]
      exact ih
    · rw [run,count,heightSum,energy,measure_iff (low_run w)]; exact ih

theorem equal_energy {u v : Walk} (h : run u = run v) : energy u = energy v := by
  have he := (measures_run u).2
  rw [h,equal_height h,equal_count h,(measures_run v).2] at he
  omega

theorem zero_energy {w : Walk} (h : run w = 1) : energy w = 0 :=
  equal_energy (v := []) h

end
end Burau4.Compass.Signal
