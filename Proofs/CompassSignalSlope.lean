import Proofs.CompassSignalCounters

/-! The right logarithmic derivative determines four binomial moments. -/
namespace Burau4.Compass.Signal
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Matrix

def h0 : Mat := !![0,0,0; 0,-8,-24; 0,3,8]
def h1 : Mat := !![-8,-24,-72; -24,-56,-168; 9,21,64]
def h2 : Mat := !![-48,-72,-240; -72,-96,-336; 30,42,144]
def h3 : Mat := !![-48,-48,-192; -48,-48,-192; 24,24,96]

def table (s : Counts) : Mat := s.a • h0 + s.b • h1 + s.c • h2 + s.d • h3

theorem table_zero : table start = 0 := by simp [start,table]

theorem table_up (i : ℤ) (s : Counts) :
    i • diff + step * table s = table (up i s) * step := by
  have hd : diff = h0 * step := by ext j k; fin_cases j <;> fin_cases k <;> decide
  have ha : step * h0 = (h0+h1) * step := by ext j k; fin_cases j <;> fin_cases k <;> decide
  have hb : step * h1 = (h1+h2) * step := by ext j k; fin_cases j <;> fin_cases k <;> decide
  have hc : step * h2 = (h2+h3) * step := by ext j k; fin_cases j <;> fin_cases k <;> decide
  have he : step * h3 = h3 * step := by ext j k; fin_cases j <;> fin_cases k <;> decide
  simp only [table,up,mul_add,mul_smul_comm,hd,ha,hb,hc,he,add_mul,smul_mul_assoc,
    add_smul,smul_add]
  abel

theorem read_table {s t : Counts} (h : table s = table t) :
    s.a = t.a ∧ s.b = t.b ∧ s.c = t.c ∧ s.d = t.d := by
  have a := congrArg (fun X : Mat => X 1 1) h
  have b := congrArg (fun X : Mat => X 0 0) h
  have c := congrArg (fun X : Mat => X 0 1) h
  have d := congrArg (fun X : Mat => X 0 2) h
  simp [table,h0,h1,h2,h3] at a b c d
  omega

theorem run_slope (w : Walk) : slope (run w) = table (count w) * value (run w) := by
  induction w with
  | nil => rw [run,slope_one,count,table_zero,zero_mul]
  | cons p w ih =>
    obtain ⟨i,_|_⟩ := p
    · have h := ih
      rw [← undo i w,slope_mul,value_mul,slope_forward,value_forward] at h
      rw [count]
      apply_fun (step * ·) using (show Function.Injective (step * ·) from by
        intro X Y e
        simpa only [← mul_assoc,step_left,one_mul] using congrArg (undoStep * ·) e)
      apply add_left_cancel (a := (i • diff) * value (run ((i,false)::w)))
      dsimp only
      rw [h,← mul_assoc step,← add_mul,table_up,up_down,mul_assoc]
    · rw [run,slope_mul,value_mul,slope_forward,value_forward,ih,← mul_assoc step,
        ← add_mul,table_up,mul_assoc,count]

theorem equal_moments {u v : Walk} (h : run u = run v) :
    (count u).a = (count v).a ∧ (count u).b = (count v).b ∧
    (count u).c = (count v).c ∧ (count u).d = (count v).d := by
  have he := run_slope u
  rw [h,run_slope,run_value] at he
  exact read_table ((move ^ heightSum v).isUnit.mul_right_cancel he.symm)

end
end Burau4.Compass.Signal
