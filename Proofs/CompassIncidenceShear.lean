import Proofs.CompassIncidenceFixed

/-! Shearing is conjugation by a diagonal matrix. Preserving the axis forces matrix equality. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Matrix NormalizedReflectionFrame

def stretch : M := diagonal ![T 1,1,1]

theorem shear_matrix (x : F2) : X (shear 1 x)*stretch = stretch*X x := by
  induction x using FreeGroup.induction_on with
  | one => simp [X_one]
  | of d =>
    cases d
    · change X (shear 1 axisGen)*stretch = stretch*X axisGen
      rw [shear_a,← zpow_one axisGen,axis_matrix,stretch,diagonalStep,
        diagonal_mul_diagonal,diagonal_mul_diagonal]
      congr 1; funext i; exact mul_comm _ _
    · change X (shear 1 crossGen)*stretch = stretch*X crossGen
      rw [shear_b,X_mul,axis_matrix,cross_X.1]
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp only [stretch,diagonalStep,Matrix.mul_diagonal,Matrix.diagonal_mul] <;>
        simp [exch,refl,-T_mul]
      rw [← T_add,neg_add_cancel,T_zero]
  | inv_of d ih =>
    rw [map_inv]
    have e := congrArg (fun A => X (shear 1 (FreeGroup.of d))⁻¹ * A * X (FreeGroup.of d)⁻¹) ih
    rw [← mul_assoc,← X_mul,inv_mul_cancel,X_one,one_mul,mul_assoc,mul_assoc,← X_mul,
      mul_inv_cancel,X_one,mul_one] at e
    exact e.symm
  | mul u v a b => rw [map_mul,X_mul,X_mul,mul_assoc,b,← mul_assoc,a,mul_assoc]

theorem shear_side (x : F2) :
    X (shear 1 x) 0 0 = X x 0 0 ∧ X (shear 1 x) 1 0*T 1 = X x 1 0 ∧
    X (shear 1 x) 2 0*T 1 = X x 2 0 := by
  have hh (i : Fin 3) := congrArg (fun A : M => A i 0) (shear_matrix x)
  have he := hh 0
  have u := hh 1
  have v := hh 2
  simp only [stretch,mul_diagonal,diagonal_mul] at he u v
  have ht : (T 1 : R) ≠ 0 := by
    intro hz; have := (top_T 1).first; simp [hz] at this
  refine ⟨mul_right_cancel₀ ht ?_,?_,?_⟩
  · rw [mul_comm (X x 0 0)]; exact he
  · exact u.trans (one_mul _)
  · exact v.trans (one_mul _)



theorem fixed_matrix {x : F2} (hx : ¬ Moves x) : X (shear 1 x) = X x := by
  simp only [Moves,ne_eq,not_or,not_not] at hx
  have hb (i : Fin 3) (hi : i ≠ 0) : ∀ j, X (shear 1 x) i j = X x i j := by
    intro j
    have e := congrArg (fun A : M => A i j) (shear_matrix x)
    simp only [stretch,mul_diagonal,diagonal_mul] at e
    fin_cases i
    · contradiction
    all_goals have ht : (T 1 : R) ≠ 0 := by intro hz; have := (top_T 1).first; simp [hz] at this
    all_goals fin_cases j <;> simp [hx.1,hx.2,-T_mul,ht] at e ⊢ <;> exact e
  let z := shear 1 x * x⁻¹
  have row (i : Fin 3) (hi : i ≠ 0) (j : Fin 3) : X z i j = (1:M) i j := by
    have he : X x * X x⁻¹ = 1 := by rw [← X_mul,mul_inv_cancel,X_one]
    unfold z; rw [X_mul,← he]
    simp only [Matrix.mul_apply,hb i hi]
  have h₁ := row 1 (by decide)
  have h₂ := row 2 (by decide)
  have hd := det_X z
  simp [Matrix.det_fin_three,h₁,h₂] at hd
  have ht : (X z).trace = 3 := by
    rw [Matrix.trace_fin_three,hd,h₁,h₂]
    simp
    norm_num
  have he := trace_test z ht
  unfold z at he; rwa [map_mul,map_inv,mul_inv_eq_one,← folded_eq] at he
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
