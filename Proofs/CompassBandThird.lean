import Proofs.CompassBandWeight

/-! The cubic reading from the fixed row and column of the step at one. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven

theorem third_mul (x y : R) :
    mom 3 (x*y) = mom 3 x * mom 0 y + 3 * mom 2 x * mom 1 y +
      3 * mom 1 x * mom 2 y + mom 0 x * mom 3 y := by
  induction x using LaurentPolynomial.induction_on' with
  | add x z h k => rw [add_mul,map_add,map_add,map_add,map_add,map_add,h,k]; ring
  | C_mul_T n a =>
    induction y using LaurentPolynomial.induction_on' with
    | add x z h k => rw [mul_add,map_add,map_add,map_add,map_add,map_add,h,k]; ring
    | C_mul_T m b =>
      have sc (i j : ℤ) : LaurentPolynomial.C i * T j = i • (T j : R) := by
        simp [zsmul_eq_mul]
      simp only [sc,smul_mul_assoc,mul_smul_comm,← T_add,map_zsmul,mom_t]
      simp only [zsmul_eq_mul]
      ring

theorem m_three : mom 3 1 = 0 := by simpa using mom_t 3 0
theorem thirdP : mom 3 P = 0 := by simpa using m3p1 0

def cubic (X : M) := read 3 X 0 + read 3 X 1 + 4*read 3 X 2

theorem third_forward {X : M} {s : Counts} (h : Low X s) (i : ℤ) :
    cubic (forward i * X) =
    cubic X + 36*i+24*s.a+48*i^2*(s.a+4*s.b)-12*i*sideSum X := by
  obtain ⟨a,b,c⟩ := probe_forward i X
  unfold Low read at h
  obtain ⟨u,_,w,r,_,t⟩ := h
  simp only [cubic,sideSum,read,a,b,c,map_add,third_mul,second_mul,(moments_mul _ _).1,
    (moments_mul _ _).2,map_neg,massP,slopeP,bendP,thirdP,J,map_sub,m_zero,m_one,m_two,
    m_three,mom_t,u,w,r,t]
  ring

def cubes : Walk → ℤ
  | [] => 0
  | (i,true)::l => cubes l + (i+2*(count l).a)^3
  | (i,false)::l => cubes l - (-i+2*(count l).a)^3

def formula (X : M) (s : Counts) (k : ℤ) : Prop :=
  cubic X + 12*s.a*sideSum X + 192*s.a^2*s.b = 48*k - 12*(s.a+2*s.b)

theorem formula_step {X : M} {s : Counts} (h : Low X s) (ht : total X = 16*s.a^2) (i k : ℤ) :
    formula (forward i * X) (up i s) (k+(i+2*s.a)^3) ↔ formula X s k := by
  simp only [formula,third_forward h i,(second_forward h i).2,ht,up]
  constructor <;> intro he <;> linear_combination he

theorem formula_run (w : Walk) : formula (run w) (count w) (cubes w) := by
  induction w with
  | nil => simp [run,count,start,cubes,formula,cubic,read,probe,m_three]
  | cons p w ih =>
    obtain ⟨i,_|_⟩ := p
    · apply (formula_step (low_run _) (measures_run _).1 i _).mp
      rw [undo,count,up_down,cubes]
      have he : i+2*(down i (count w)).a = -i+2*(count w).a := by simp [down]; ring
      rw [he,sub_add_cancel]; exact ih
    · rw [run,count,cubes,formula_step (low_run w) (measures_run w).1]
      exact ih

theorem equal_cubes {u v : Walk} (h : run u = run v) : cubes u = cubes v := by
  have he := formula_run u
  have ht := formula_run v
  unfold formula at he ht
  rw [h,equal_count h,ht] at he
  omega

theorem zero_cubes {w : Walk} (h : run w = 1) : cubes w = 0 :=
  equal_cubes (v := []) h

end
end Burau4.Compass.Signal.Band
