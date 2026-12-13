import Proofs.CompassSevenMinority

/-! Translating every index by a common integer conjugates all the singleton turns. -/
namespace Burau4.Compass.Seven
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame

def diag (x y : R) : M := Matrix.diagonal ![x,y,1]

theorem diag_mul (x y a b : R) :
    diag x y * diag a b = diag (x*a) (y*b) := by
  rw [diag,diag,diag,Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> simp

theorem diag_ax (n : ℤ) : ∃ x y, (A^n).val = diag x y := by
  obtain ⟨x,y,h,_,_⟩ := A_power n
  refine ⟨x,y,h.trans ?_⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem diag_axis (n : ℤ) (x y : R) :
    diag x y * (A^n).val = (A^n).val * diag x y := by
  obtain ⟨a,b,h⟩ := diag_ax n
  rw [h,diag_mul,diag_mul,mul_comm x,mul_comm y]

theorem diag_edge (x : R) : diag x 1 * E.val = E.val * diag x 1 := by
  rw [diag,E_val]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

theorem diag_atom (x : R) (n : ℤ) :
    diag x 1 * (atom n).val = (atom n).val * diag x 1 := by
  simp only [atom,Units.val_mul]
  rw [← mul_assoc,← mul_assoc,diag_axis,mul_assoc _ (diag x 1),diag_edge,← mul_assoc,
    mul_assoc,diag_axis,← mul_assoc]

theorem diag_swap (y : R) : diag y y * swap.val = swap.val * diag y y := by
  have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
  rw [diag,hs]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

theorem shift_atom {k : ℤ} {x y a b : R} (h : (A^k).val = diag x y)
    (hi : (A^(-k)).val = diag a b) (i : ℤ) :
    (atom (i+k)).val * diag y y = diag y y * (atom i).val := by
  have h₁ : x*a = 1 ∧ y*b = 1 := by
    have hh : (A^k * A^(-k)).val = 1 := by rw [← zpow_add]; simp
    rw [Units.val_mul,h,hi,diag_mul] at hh
    exact ⟨by simpa [diag] using congrArg (fun M : M => M 0 0) hh,
      by simpa [diag] using congrArg (fun M : M => M 1 1) hh⟩
  have hd : diag y y = (A^k).val * diag (a*y) 1 := by
    rw [h,diag_mul,← mul_assoc,h₁.1,one_mul,mul_one]
  have ht : atom (i+k) * A^k = A^k * atom i := by
    rw [atom,atom,neg_add,add_comm i k,zpow_add,← mul_assoc,← mul_assoc,
      mul_assoc _ (A ^ (-i + -k)),← zpow_add]
    rw [← zpow_add]; simp
  rw [hd,← mul_assoc,← Units.val_mul,ht,Units.val_mul,mul_assoc,mul_assoc,diag_atom]


theorem shift_vec {k : ℤ} {x y a b : R} (h : (A^k).val = diag x y)
    (hi : (A^(-k)).val = diag a b) (p : List ℤ) :
    (pathM (p.map (·+k))).val * diag y y = diag y y * (pathM p).val := by
  induction p with
  | nil => simp [pathM_nil]
  | cons i p ih =>
    rw [List.map_cons,pathM_cons,pathM_cons]
    simp only [Units.val_mul]
    rw [mul_assoc,ih,← mul_assoc,mul_assoc _ swap.val,← diag_swap,
      ← mul_assoc,shift_atom h hi,mul_assoc,mul_assoc,mul_assoc]

theorem translate {p q : List ℤ} (he : pathM p = pathM q) (k : ℤ) :
    pathM (p.map (·+k)) = pathM (q.map (·+k)) := by
  obtain ⟨x,y,h⟩ := diag_ax k
  obtain ⟨a,b,hi⟩ := diag_ax (-k)
  have hh : (A^k * A^(-k)).val = 1 := by rw [← zpow_add]; simp
  rw [Units.val_mul,h,hi,diag_mul] at hh
  have hb : y*b = 1 := by simpa [diag] using congrArg (fun M : M => M 1 1) hh
  have hd : diag y y * diag b b = 1 := by
    rw [diag_mul,hb,diag]
    rw [show (![1,1,1] : Fin 3 → R) = fun _ => 1 by funext i; fin_cases i <;> rfl,Matrix.diagonal_one]
  have hm := shift_vec h hi p
  rw [he,← shift_vec h hi q] at hm
  apply Units.ext
  simpa only [mul_assoc,hd,mul_one] using congrArg (· * diag b b) hm
end
end Burau4.Compass.Seven
