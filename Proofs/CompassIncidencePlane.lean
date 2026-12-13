import Proofs.CompassIncidenceShear

/-! The peripheral scalar plane has a constant defining equation. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Matrix

def cut (x : F2) := X x 1 0 + X x 2 0

def hit (x : F2) := cut x = 0

theorem hit_base {x : F2} (hx : hit x) : V x = 1 := by
  obtain ⟨j,hj⟩ := power_value x
  have he := congrArg (Seven.mom 0) hx
  rw [cut,map_add,map_zero] at he
  change V x 1 0 + V x 2 0 = 0 at he
  rw [hj] at he
  change bottom j 0 = 0 at he
  rw [(bottom_row j).1] at he
  rw [hj,he,powerB,zpow_zero,V_one]

def axis : Fin 3 → R := ![1,0,0]
def seed : Fin 3 → R := ![0,1,-1]
def weight := T (-1) * (T (-1) : R)
def invol := diagonalStep 1 * refl

theorem loop_matrix : X loop = invol * invol := by
  have h := color_matrix 1
  rw [zpow_one] at h
  have a : X (color false) = diagonalStep 1 := by rw [← axis_matrix,zpow_one]; rfl
  rw [loop,X_mul,a,h,invol]
  simp only [mul_assoc]

theorem half_seed : invol *ᵥ seed = (T (-1) : R) • seed := by
  have ht : (T 1 : R)*T (-1)=1 := by rw [← T_add,add_neg_cancel,T_zero]
  have h : refl *ᵥ seed = ![0,T (-1)*T (-1),-T (-1)] := by
    funext j
    fin_cases j <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,refl,seed,P,Sides.S,B,C',-T_mul]
    all_goals first | ring1 | linear_combination ht
  rw [invol,← mulVec_mulVec,h]
  funext j
  fin_cases j <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,diagonalStep,seed,-T_mul]
  rw [← mul_assoc,ht,one_mul]

theorem half_axis : invol *ᵥ axis = (T (-1) : R) • axis := by
  funext j
  fin_cases j <;> simp [invol,Matrix.mulVec,dotProduct,Fin.sum_univ_three,diagonalStep,axis,refl,-T_mul]



theorem column (x : F2) (i : Fin 3) : (X x *ᵥ axis) i = X x i 0 := by
  simp [mulVec,axis,dotProduct,Fin.sum_univ_three]

theorem loop_eigen {v : Fin 3 → R} (h : v 1 + v 2 = 0) : X loop *ᵥ v = weight • v := by
  have he : v = v 0 • axis + v 1 • seed := by
    funext j
    fin_cases j <;> simp [axis,seed]
    exact eq_neg_of_add_eq_zero_right h
  rw [loop_matrix,← mulVec_mulVec]
  have hv : invol *ᵥ v = (T (-1) : R) • v := by
    conv_lhs => rw [he,mulVec_add,mulVec_smul,mulVec_smul,half_axis,half_seed]
    rw [smul_comm (v 0),smul_comm (v 1),← smul_add,← he]
  rw [hv,mulVec_smul,hv,smul_smul,weight]

def transported (x : F2) := x⁻¹*loop*x

theorem hit_transport {x : F2} (hx : hit x) : ¬ Moves (transported x) := by
  have h : X loop *ᵥ (X x *ᵥ axis) = weight • (X x *ᵥ axis) :=
    loop_eigen (by rw [column,column]; exact hx)
  have he : X (transported x) *ᵥ axis = weight • axis := by
    rw [transported,X_mul,X_mul,← mulVec_mulVec,← mulVec_mulVec,h,mulVec_smul,
      mulVec_mulVec,← X_mul,inv_mul_cancel,X_one,one_mulVec]
  simp only [Moves,← column,he]
  simp [axis]
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
