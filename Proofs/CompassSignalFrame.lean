import Proofs.CompassSignalKernel

/-! An integral Laurent frame for the signed walk. -/
namespace Burau4.Compass.Signal
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame Matrix
abbrev Walk := List (ℤ × Bool)

def forward (i : ℤ) : M := !![0,1,0; -P,0,J*T i; T (-i),0,P]
def backward (i : ℤ) : M := !![0,-P,J*T i; 1,0,0; 0,T (-i),P]

theorem back (i : ℤ) : forward i * backward i = 1 := by
  apply Matrix.ext; intro a b
  fin_cases a <;> fin_cases b <;>
    simp [forward,backward,Matrix.mul_apply,Fin.sum_univ_three,J];
    ring

def run : Walk → M
  | [] => 1
  | (i,true)::l => forward i * run l
  | (i,false)::l => backward i * run l

theorem undo (i : ℤ) (w : Walk) : forward i * run ((i,false)::w) = run w := by
  rw [run,← mul_assoc,back,one_mul]

def frame := diagonal ![(1 : R),1,1+T 1]

private theorem frame_ne (k : Fin 3) : ![(1 : R),1,1+T 1] k ≠ 0 := by
  have ht := Seven.mom_t 0 0
  rw [T_zero] at ht
  fin_cases k <;> simp
  intro h
  have he := congrArg (Seven.mom 0) h
  simp [ht,Seven.mom_t] at he

theorem frame_left {X Y : M} (h : frame * X = frame * Y) : X = Y := by
  apply Matrix.ext; intro i j
  have he := congrArg (fun Z : M => Z i j) h
  simp only [frame,diagonal_mul] at he
  exact mul_left_cancel₀ (frame_ne i) he

theorem frame_right {X Y : M} (h : X * frame = Y * frame) : X = Y := by
  apply Matrix.ext; intro i j
  have he := congrArg (fun Z : M => Z i j) h
  simp only [frame,mul_diagonal] at he
  exact mul_right_cancel₀ (frame_ne j) he

def transformed (w : Words) := (action w).val.map twist

theorem trans_mul (x y : Words) : transformed (x*y) = transformed x * transformed y := by
  simp [transformed,Matrix.map_mul]

theorem trans_one : transformed 1 = 1 := by simp [transformed]

theorem trans_of (i : ℤ) :
    transformed (FreeGroup.of i) * frame = frame * forward i := by
  have hs : swap.val.map twist = !![0,1,0;1,0,0;0,0,1] := by
    change (!![0,1,0;1,0,0;0,0,1] : M).map twist = _
    apply Matrix.ext; intro a b; fin_cases a <;> fin_cases b <;> simp
  have hu : (atom i).val.map twist = !![1,0,0;0,-P,B i;0,C' i,P] := by
    rw [atom_twisted]
    simp only [P,neg_sub,B,C',Sides.S]
  have hb : B i * (1+T 1) = J*T i := by simpa [C'] using bc i 0
  rw [transformed,action_of,Units.val_mul,Matrix.map_mul,hs,hu]
  apply Matrix.ext; intro a b
  fin_cases a <;> fin_cases b <;>
    simp [frame,forward,Matrix.mul_apply,Fin.sum_univ_three,hb,C',mul_comm P]

theorem mk_pos (i : ℤ) (w : Walk) :
    FreeGroup.mk ((i,true)::w) = FreeGroup.of i * FreeGroup.mk w := rfl
theorem mk_neg (i : ℤ) (w : Walk) :
    FreeGroup.mk ((i,false)::w) = (FreeGroup.of i)⁻¹ * FreeGroup.mk w := rfl

theorem intertwine (w : Walk) : transformed (FreeGroup.mk w) * frame = frame * run w := by
  induction w with
  | nil => change transformed 1 * frame = frame * 1; rw [trans_one,one_mul,mul_one]
  | cons p w ih =>
    obtain ⟨i,_|_⟩ := p
    · have h : transformed (FreeGroup.of i)⁻¹ * frame = frame * backward i := by
        rw [← one_mul (frame * backward i),← trans_one,← inv_mul_cancel (FreeGroup.of i),
          trans_mul,mul_assoc,← mul_assoc _ frame,trans_of,mul_assoc,back,mul_one]
      rw [mk_neg,trans_mul,mul_assoc,ih,← mul_assoc,h,run,mul_assoc]
    · rw [mk_pos,trans_mul,mul_assoc,ih,← mul_assoc,trans_of,run,mul_assoc]


private theorem untwist (f : R) : twist (twist f) = f := by
  have ht : twist (T 1) = -T 1 := by rw [twist,eval₂_T,zpow_one]; rfl
  have hu : twist (T (-1)) = -T (-1) := by rw [twist,eval₂_T,zpow_neg_one]; rfl
  induction f using LaurentPolynomial.induction_on with
  | h_C a =>
    have hc : LaurentPolynomial.C a = (a : R) := by simp
    rw [hc,map_intCast,map_intCast]
  | h_add h g => rw [map_add,map_add,h,g]
  | h_C_mul_T n a ih => rw [T_add,← mul_assoc,map_mul,map_mul,ih,ht,map_neg,ht,neg_neg]
  | h_C_mul_T_Z n a ih =>
    rw [sub_eq_add_neg,T_add,← mul_assoc,map_mul,map_mul,ih,hu,map_neg,hu,neg_neg]

theorem run_eq {u v : Walk} :
    run u = run v ↔ action (FreeGroup.mk u) = action (FreeGroup.mk v) := by
  constructor
  · intro h
    have he := frame_right ((intertwine u).trans (by rw [h,← intertwine]))
    apply Units.ext
    apply Matrix.ext; intro i j
    have ht := congrArg (fun Z : M => twist (Z i j)) he
    simpa only [transformed,Matrix.map_apply,untwist] using ht
  · intro h
    apply frame_left
    rw [← intertwine,← intertwine,transformed,transformed,h]

theorem run_one (w : Walk) : run w = 1 ↔ action (FreeGroup.mk w) = 1 := by
  have h := run_eq (u := w) (v := [])
  change (run w = 1 ↔ action (FreeGroup.mk w) = action 1) at h
  rwa [map_one] at h
end
end Burau4.Compass.Signal
