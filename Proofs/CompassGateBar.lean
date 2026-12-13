import Proofs.CompassGateStage

/-! The transverse normal form is closed under Laurent inversion. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

theorem refl_bar : refl.map invert = diagonalStep 1 * refl * diagonalStep (-1) := by
  have hb : invert (B 0) = T 1 * B 0 := by
    simp only [B,bar_S,map_mul,map_add,map_one,invert_T,neg_neg,T_zero,one_mul]
    rw [mul_left_comm,mul_add (T 1),mul_one,← T_add,add_neg_cancel,T_zero,add_comm]
  have hc : invert (C' 0) = C' 0*T (-1) := by
    simp only [C',neg_zero,T_zero,mul_one,map_add,map_one,invert_T]
    rw [add_mul,one_mul,← T_add,add_neg_cancel,T_zero,add_comm]
  have a : T (-1)*((T 1):R)=1 := by rw [← T_add,neg_add_cancel,T_zero]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [refl,diagonalStep,hb,hc,bar_P,a]

theorem step_bar (i : ℤ) : (diagonalStep i).map invert = diagonalStep (-i) := by
  apply Matrix.ext; intro j k
  fin_cases j <;> fin_cases k <;> simp [diagonalStep]

theorem Stage.bar_move {A : M} (h : Stage A) : Stage (refl.map invert * A) := by
  rw [refl_bar,mul_assoc,mul_assoc]
  exact ((h.turn _).flip.turn _)

theorem Stage.bar_blocks {A : M} (h : Stage A) (w : List ℤ) :
    Stage ((blocks w).map invert * A) := by
  induction w with
  | nil => simpa [blocks] using h
  | cons i l ih =>
    rw [blocks,Matrix.map_mul,Matrix.map_mul,step_bar,mul_assoc,mul_assoc]
    exact ih.bar_move.turn _

theorem Stage.bar {A : M} (h : Stage A) : Stage (A.map invert) := by
  rcases h with ⟨i,rfl⟩|⟨i,j,w,t,rfl⟩
  · exact .inl ⟨_,step_bar _⟩
  rw [front,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,step_bar,step_bar,mul_assoc,mul_assoc]
  exact ((show Stage (diagonalStep (-j)) from .inl ⟨_,rfl⟩).bar_blocks w).bar_move.turn _

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
