import Proofs.CompassBandBound

/-! Two vertex generators preserve the distinguished coordinate. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame Seven Matrix

abbrev F2 := FreeGroup Bool

def X (f : F2) := (folded f).val.map twist
def V (f : F2) := value (X f)
def D (f : F2) := slope (X f)

theorem X_one : X 1 = 1 := by simp [X]
theorem X_mul (f g : F2) : X (f*g) = X f * X g := by simp [X,Matrix.map_mul]
theorem V_one : V 1 = 1 := by rw [V,X_one,value_one]
theorem D_one : D 1 = 0 := by rw [D,X_one,slope_one]
theorem V_mul (f g : F2) : V (f*g) = V f * V g := by rw [V,X_mul,value_mul]; rfl
theorem D_mul (f g : F2) : D (f*g) = D f * V g + V f * D g := by rw [D,X_mul,slope_mul]; rfl

theorem xt : twist (T 1) = -T 1 := by rw [twist,eval₂_T,zpow_one]; rfl
theorem xu : twist (T (-1)) = -T (-1) := by rw [twist,eval₂_T,zpow_neg_one]; rfl

def diagonalStep (k : ℤ) : M := diagonal ![T (-k),T k,1]

theorem axis_matrix (k : ℤ) : X (axisGen^k) = diagonalStep k := by
  have ha : X axisGen = diagonalStep 1 := by
    rw [X,axisGen,folded,FreeGroup.lift_apply_of]
    change (diagonal ![-T (-1),-t,1]).map twist = _
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [diagonalStep,t,xt,xu]
  have hi : X axisGen⁻¹ = diagonalStep (-1) := by
    rw [X,map_inv,axisGen,folded,FreeGroup.lift_apply_of]
    change (diagonal ![-t,-T (-1),1]).map twist = _
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [diagonalStep,t,xt,xu]
  have hh (i j : ℤ) : diagonalStep (i+j) = diagonalStep i * diagonalStep j := by
    rw [diagonalStep,diagonalStep,diagonalStep,diagonal_mul_diagonal]
    congr 1
    funext l
    fin_cases l
    · exact (congrArg (fun x => (T x : R)) (neg_add i j)).trans (T_add _ _)
    · exact T_add i j
    · exact (one_mul (1 : R)).symm
  induction k using Int.induction_on with
  | zero =>
    rw [zpow_zero,X_one]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [diagonalStep]
  | succ n ih => rw [zpow_add_one,X_mul,ih,ha,hh]
  | pred n ih => rw [zpow_sub_one,X_mul,ih,hi,sub_eq_add_neg,hh]

def J0 (k : ℤ) : Mat := !![-k,0,0;0,k,0;0,0,0]

theorem axis_value (k : ℤ) : V (axisGen^k) = 1 := by
  rw [V,axis_matrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp [value,diagonalStep,m_zero,mom_t]

theorem axis_slope (k : ℤ) : D (axisGen^k) = J0 k := by
  rw [D,axis_matrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp [slope,diagonalStep,J0,m_one,mom_t]

end
end Burau4.Compass.Signal.Band
