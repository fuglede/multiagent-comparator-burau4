import Proofs.SixTurns
import Mathlib.Algebra.DualNumber

/-! The jet at 1 detects the residual power of A after collecting turns. -/
namespace Burau4.TurnDegrees
open LaurentPolynomial NormalizedReflectionFrame Matrix
noncomputable section

private abbrev D := DualNumber ℤ
local instance : DecidableEq D := inferInstanceAs (DecidableEq (ℤ × ℤ))
private def dual (x y : ℤ) : D := (x,y)
@[simp] private theorem dual_fst (x y : ℤ) : (dual x y).fst = x := rfl
@[simp] private theorem dual_snd (x y : ℤ) : (dual x y).snd = y := rfl
@[simp] private theorem df (x y : D) : (x*y).fst = x.fst*y.fst := rfl
@[simp] private theorem ds (x y : D) : (x*y).snd = x.fst*y.snd + x.snd*y.fst := rfl
private def parameter : Dˣ :=
  ⟨dual 1 1, dual 1 (-1), by decide, by decide⟩
private def jet : R →+* D := eval₂ (Int.castRingHom D) parameter
private def act (X : Mˣ) (v : Fin 3 → D) := X.val.map jet *ᵥ v
private theorem act_mul (X Y : Mˣ) (v : Fin 3 → D) :
    act (X*Y) v = act X (act Y v) := by
  simp [act, Matrix.map_mul, mulVec_mulVec]

/-- The first two coordinates stay equal to 1 modulo ε² and the last
stays zero modulo ε. -/
def Fixed (X : Mˣ) : Prop :=
  ∀ z : ℤ, ∃ w : ℤ, act X ![1,1,dual 0 z] = ![1,1,dual 0 w]

theorem fixed_one : Fixed 1 := fun z => ⟨z,by simp [act]⟩

theorem Fixed.mul {X Y : Mˣ} (a : Fixed X) (b : Fixed Y) : Fixed (X*Y) := by
  intro z
  obtain ⟨v,hv⟩ := b z
  obtain ⟨w,hw⟩ := a v
  exact ⟨w,by rw [act_mul,hv,hw]⟩

theorem fixed_swap : Fixed swap := by
  have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
  intro z
  refine ⟨z,?_⟩
  funext i
  fin_cases i <;> simp [act,hs,mulVec,dotProduct,Fin.sum_univ_three]

private theorem jt : jet t = dual 1 1 := by
  simp [jet,t,eval₂_T,parameter]

private theorem ju : jet (T (-1)) = dual 1 (-1) := by
  simp [jet,eval₂_T]
  rfl

theorem fixed_atom (n : ℤ) : Fixed (atom n) := by
  obtain ⟨x,y,h,_,_⟩ := A_power n
  obtain ⟨u,v,k,_,_⟩ := A_power (-n)
  have he : x*u=1 ∧ y*v=1 := by
    have e : (A ^ n * A ^ (-n)).val = 1 := by rw [← zpow_add]; simp
    rw [Units.val_mul,h,k] at e
    constructor
    · simpa using congrArg (fun X : M => X 0 0) e
    · simpa using congrArg (fun X : M => X 1 1) e
  intro z
  refine ⟨-(jet v).fst-z,?_⟩
  have es : jet LaurentNorm.s = dual 2 0 := by
    change jet (t + T (-1)) = _
    rw [map_add,jt,ju]; rfl
  have ej := congrArg jet he.2
  rw [map_mul,map_one] at ej
  funext i
  fin_cases i <;> simp only [act,atom,Units.val_mul,h,k,E_val] <;>
    simp [mulVec,dotProduct,Fin.sum_univ_three,he.1,es,jt,ju]
  all_goals simp only [show dual 2 0 - 1 = 1 by rfl,show 1 - dual 2 0 = -1 by rfl,
    show 1 - dual 1 1 = dual 0 (-1) by rfl,show 1 - dual 1 (-1) = dual 0 1 by rfl, mul_one,ej]
  all_goals ext <;> simp [sub_eq_add_neg]

private theorem axis_deriv (n : ℤ) :
    let x := jet ((A^n).val 1 1)
    x.fst*x.fst = 1 ∧ x.snd = n*x.fst := by
  have ha : A.val = !![-T (-1),0,0;0,-t,0;0,0,1] := by
    rw [A, folded, FreeGroup.lift_apply_of]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hi : A⁻¹.val = !![-t,0,0;0,-T (-1),0;0,0,1] := by
    rw [A, folded, FreeGroup.lift_apply_of]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add,zpow_one,Units.val_mul,ha]
    simp [Matrix.mul_apply,Fin.sum_univ_three,jt] at ih ⊢
    rw [ih.1,ih.2]; simp
    ring
  | pred n ih =>
    rw [sub_eq_add_neg,zpow_add,zpow_neg_one,Units.val_mul,hi]
    simp [Matrix.mul_apply,Fin.sum_univ_three,ju] at ih ⊢
    rw [ih.1,ih.2]; simp
    ring

theorem drift_zero {n : ℤ} (h : Fixed (A^n)) : n = 0 := by
  obtain ⟨w,hw⟩ := h 0
  obtain ⟨x,y,hxy,_,_⟩ := A_power n
  have hy : jet y = 1 := by
    simpa [act,hxy,mulVec,dotProduct,Fin.sum_univ_three] using congrFun hw 1
  have hd := (axis_deriv n).2
  rw [hxy] at hd
  simpa [hy] using hd.symm

end
end Burau4.TurnDegrees
