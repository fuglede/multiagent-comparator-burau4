import Proofs.CompassGateShear

/-! Two diagonal conjugations turn orthogonality of two axes into a matrix equality. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open NormalizedReflectionFrame

def other (x : F2) := axisGen * shear 1 x * axisGen⁻¹
def defect (x : F2) := x⁻¹ * other x
def probe (x : F2) := foldFree (shear 1 (defect x) * (defect x)⁻¹)

theorem other_eq (x : F2) (i : Fin 3) (h : X x 1 0=0) :
    X (other x) i 0 = X x i 0 := by
  obtain ⟨a,b,c⟩ := shear_side x
  have t : X axisGen = diagonalStep 1 := by rw [← axis_matrix,zpow_one]
  have u : X axisGen⁻¹ = diagonalStep (-1) := by rw [← axis_matrix,zpow_neg_one]
  rw [other,X_mul,X_mul,t,u]
  fin_cases i <;> simp only [diagonalStep,Matrix.mul_diagonal,Matrix.diagonal_mul] <;> simp [-T_mul]
  · rw [a,mul_right_comm,← T_add,neg_add_cancel,T_zero,one_mul]
  · rw [mul_assoc,b,h,mul_zero]
  · exact c

theorem fixed_defect {x : F2} (h : X x 1 0=0) : ¬ Moves (defect x) := by
  have e (i : Fin 3) : X (defect x) i 0 = (1:M) i 0 := by
    have t : X x⁻¹ * X x = 1 := by rw [← X_mul,inv_mul_cancel,X_one]
    rw [defect,X_mul,← t]
    simp only [Matrix.mul_apply,fun j => other_eq x j h]
  simp [Moves,e]

theorem probe_kernel {x : F2} (h : X x 1 0=0) : rho (probe x) = 1 := by
  rw [probe,map_mul,map_inv,map_mul,map_inv,mul_inv_eq_one,← rho_eq]
  exact fixed_matrix (fixed_defect h)

theorem probe_one (x : F2) : probe x=1 ↔ defect x ∈ H := by
  rw [probe,← fixed_iff,← mul_inv_eq_one (a := shear 1 (defect x))]
  exact ⟨fun h => foldFree_injective (h.trans (map_one foldFree).symm),fun h => by rw [h,map_one]⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
