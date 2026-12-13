import Proofs.CompassMatchPackets

/-! Pull a column back through a fixed word at a cost of one degree per letter. Scaling the last coordinate cancels the double pole of the inverse P step. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

def weight : PM := !![1,0,0; 0,1,0; 0,0,X]
def unweight : PM := !![X,0,0; 0,X,0; 0,0,1]

def undoStep (d : Bool) : PM :=
  if d then !![0,1,0;0,0,1;-X,-1-X,-1-X]
  else !![0,0,1;-X,-1-X,-1-X;0,X,0]

def undo : List Bool → PM
  | [] => 1
  | d :: u => undo u * undoStep d

def pull (u : List Bool) := unweight * undo u * weight

theorem undo_step (d : Bool) : undoStep d * (weight * step X d) = (X : ℤ[X]) • weight := by
  cases d <;> simp [undoStep,weight,step]
  all_goals ring

theorem undo_spec (u : List Bool) : undo u * (weight * pencil u) = lift u.length weight := by
  induction u with
  | nil => simp [undo,lift,pencil]
  | cons d u ih =>
    rw [undo,pencil_cons,← mul_assoc weight,mul_assoc,← mul_assoc (undoStep d),undo_step,
      smul_mul_assoc,mul_smul_comm,ih,List.length_cons,lift,lift,← mul_smul,pow_succ']

theorem pull_spec (u : List Bool) : pull u * pencil u = lift (u.length+1) 1 := by
  have he : unweight * weight = (X : ℤ[X]) • (1 : PM) := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [unweight,weight]
  rw [pull,mul_assoc,mul_assoc,undo_spec,lift,mul_smul_comm,he,← mul_smul,lift,pow_succ]

variable {r s : ℕ} {A B : PM}

theorem cap.mul (ha : cap r A) (hb : cap s B) : cap (r+s) (A*B) :=
  OpenSlot.prod_degree ha hb

theorem cap.mono (h : cap r A) (hr : r ≤ s) : cap s A :=
  fun i j => (h i j).trans hr

theorem cap.neg (h : cap r A) : cap r (-A) := by
  simpa [cap] using h

theorem undo_bound (u : List Bool) : cap u.length (undo u) := by
  induction u with
  | nil => intro i j; simp [undo,Matrix.one_apply]; split <;> simp
  | cons d u ih =>
    refine ih.mul ?_
    intro i j
    cases d <;> fin_cases i <;> fin_cases j <;> simp [undoStep]
    all_goals exact (natDegree_sub_le _ _).trans (by simp)

theorem pull_bound (u : List Bool) : cap (u.length+2) (pull u) := by
  have hw : cap 1 weight := by intro i j; fin_cases i <;> fin_cases j <;> simp [weight]
  have hu : cap 1 unweight := by intro i j; fin_cases i <;> fin_cases j <;> simp [unweight]
  exact ((hu.mul (undo_bound u)).mul hw).mono (by omega)

end
end Burau4.Compass.Match
