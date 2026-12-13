import Proofs.CompassGateObstruction

/-! A transverse factor written with both end turns explicit. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def Stage (A : M) :=
  (∃ i, A = diagonalStep i) ∨
    ∃ (i j : ℤ) (w : List ℤ), 0 ∉ w ∧ A = diagonalStep i * front w * diagonalStep j

theorem step_zero : diagonalStep 0 = 1 := by rw [← axis_matrix,zpow_zero,X_one]

theorem step_add (i j : ℤ) :
    diagonalStep i * diagonalStep j = diagonalStep (i+j) := by
  rw [← axis_matrix,← axis_matrix,← X_mul,← zpow_add,axis_matrix]

theorem Stage.turn {A : M} (h : Stage A) (k : ℤ) : Stage (diagonalStep k * A) := by
  rcases h with ⟨i,rfl⟩|⟨i,j,w,t,rfl⟩
  · exact .inl ⟨_,step_add _ _⟩
  exact .inr ⟨k+i,j,w,t,by rw [← mul_assoc,← mul_assoc,step_add]⟩

theorem Stage.flip {A : M} (h : Stage A) : Stage (refl * A) := by
  rcases h with ⟨i,rfl⟩|⟨i,j,w,t,rfl⟩
  · exact .inr ⟨0,i,[],by simp,by simp [step_zero,front,blocks]⟩
  by_cases e : i=0
  · rw [e,step_zero,one_mul,front,← mul_assoc,← mul_assoc,Flank.refl_sq,one_mul]
    cases w with
    | nil => exact .inl ⟨j,by simp [blocks]⟩
    | cons a l => exact .inr ⟨a,j,l,by simp at t; exact t.2,rfl⟩
  exact .inr ⟨0,j,i::w,by simp [Ne.symm e,t],by rw [step_zero,one_mul,← mul_assoc]; rfl⟩

theorem stage_act {x : F2} (h : x ∈ H) {A : M} (e : Stage A) : Stage (X x * A) := by
  obtain ⟨l,rfl⟩ := represent h
  clear h
  induction l with
  | nil => rwa [prod_nil,X_one,one_mul]
  | cons p l ih =>
    obtain ⟨b,i⟩ := p
    rw [prod_cons,X_mul,mul_assoc]
    cases b
    · rw [show color false=axisGen from rfl,axis_matrix]
      exact ih.turn _
    rw [color_matrix,mul_assoc,mul_assoc]
    exact (ih.flip.turn _).flip

theorem stage_one : Stage 1 := .inl ⟨0,step_zero.symm⟩

theorem stage_vertex {x : F2} (h : x ∈ H) : Stage (X x) := by
  simpa only [mul_one] using stage_act h stage_one

theorem stage_left {x : F2} (h : Left x) : Stage (exch * X x * exch) := by
  have t := (stage_act (show crossGen⁻¹*x*crossGen ∈ H from h) stage_one.flip).flip
  rw [X_mul,X_mul,cross_X.1,cross_X.2,mul_one] at t
  simpa only [Flank.refl_sq,mul_one,one_mul] using
    (show Stage ((refl*refl) * (exch * X x * exch) * (refl*refl)) from by
      simpa only [mul_assoc] using t)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
