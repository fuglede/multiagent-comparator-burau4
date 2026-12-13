import Proofs.CompassSignalJet

/-! Six integer counters and a signed height. -/
namespace Burau4.Compass.Signal
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Matrix

def heightSum : Walk → ℤ
  | [] => 0
  | (_,true)::w => heightSum w + 1
  | (_,false)::w => heightSum w - 1

structure Counts where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  x : ℤ
  y : ℤ
  deriving DecidableEq, Repr

def start : Counts := ⟨0,0,0,0,0,0⟩

def up (i : ℤ) (s : Counts) : Counts :=
  ⟨i+s.a,s.a+s.b,s.b+s.c,s.c+s.d,s.y,i-s.x-s.y⟩

def down (i : ℤ) (s : Counts) : Counts :=
  ⟨s.a-i,s.b-s.a+i,s.c-s.b+s.a-i,s.d-s.c+s.b-s.a+i,i-s.x-s.y,s.x⟩

theorem up_down (i : ℤ) (s : Counts) : up i (down i s) = s := by
  cases s; simp [up,down]; omega

theorem down_up (i : ℤ) (s : Counts) : down i (up i s) = s := by
  cases s; simp [up,down]; omega

def count : Walk → Counts
  | [] => start
  | (i,true)::l => up i (count l)
  | (i,false)::l => down i (count l)

def move : Matˣ := ⟨step,undoStep,step_right,step_left⟩

theorem run_value (w : Walk) : value (run w) = (move ^ heightSum w).val := by
  induction w with
  | nil => rw [run,value_one,heightSum,zpow_zero,Units.val_one]
  | cons p w ih =>
    obtain ⟨i,_|_⟩ := p
    · have h := congrArg value (back i)
      rw [value_mul,value_one,value_forward] at h
      have hb : value (backward i) = undoStep := by
        rw [← mul_one undoStep,← h,← mul_assoc,step_left,one_mul]
      rw [run,value_mul,hb,ih,heightSum,show heightSum w - 1 = -1 + heightSum w by omega,
        zpow_add,zpow_neg_one,Units.val_mul]
      rfl
    · rw [run,value_mul,value_forward,ih,heightSum,add_comm,zpow_add,zpow_one,Units.val_mul]
      rfl

def ray (n : ℤ) : Fin 3 → ℤ := ![-1+2*n,1+2*n,-n]

theorem on_ray (w : Walk) : value (run w) *ᵥ ray 0 = ray (heightSum w) := by
  have ht (n : ℤ) : step *ᵥ ray n = ray (n+1) := by
    funext j
    fin_cases j <;> simp [step,ray,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  induction w with
  | nil => rw [run,value_one,Matrix.one_mulVec,heightSum]
  | cons p w ih =>
    obtain ⟨i,_|_⟩ := p
    · have h := congrArg value (undo i w)
      rw [value_mul,value_forward] at h
      have g : step *ᵥ (value (run ((i,false)::w)) *ᵥ ray 0) =
          step *ᵥ ray (heightSum ((i,false)::w)) := by
        rw [mulVec_mulVec,h,ih,ht,heightSum,sub_add_cancel]
      simpa only [mulVec_mulVec,← mul_assoc,step_left,one_mul,Matrix.one_mulVec] using
        congrArg (fun v => undoStep *ᵥ v) g
    · rw [run,value_mul,value_forward,← mulVec_mulVec,ih,ht,heightSum]

theorem equal_height {u v : Walk} (h : run u = run v) : heightSum u = heightSum v := by
  have he := on_ray u
  rw [h,on_ray] at he
  simpa [ray] using congrFun he.symm 2

end
end Burau4.Compass.Signal
