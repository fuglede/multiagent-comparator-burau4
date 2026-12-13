import Proofs.CompassBalanceHead

/-! One column, after exchanging the two generators, determines the next signed letter. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

open Gate

def output (x : F2) := tailCol (exchange x)

variable {i j k l : ℤ} {x y : F2}

theorem output_mul (e : output x=output y) (z : F2) :
    output (z*x) = output (z*y) := by
  have a : ∀ i, X (exchange x) i 2=X (exchange y) i 2 := by
    intro i
    fin_cases i
    · exact congrArg Col.x e
    · exact congrArg Col.y e
    exact congrArg Col.c e
  simp only [output,tailCol,map_mul,X_mul,Matrix.mul_apply,a]

theorem output_cancel (z : F2) (e : output (z*x)=output (z*y)) : output x=output y := by
  simpa only [inv_mul_cancel_left] using output_mul e z⁻¹

theorem col_change (i j k l : ℤ) (e : output x=output y) :
    frontCol i k x=pivot (Crest.flip l k) (power k (i-j)) (frontCol j l y) := by
  have h : frontCol i k x=frontCol i k y := by
    unfold frontCol look
    change (if k<0 then (output (crossGen^i*x)).swap else output (crossGen^i*x)) = _
    rw [output_mul e]
    rfl
  have g : crossGen^i*y=crossGen^(i-j)*(crossGen^j*y) := by
    rw [← mul_assoc,← zpow_add,sub_add_cancel]
  rw [h,frontCol,g,map_mul,map_zpow,exchange_b,frontCol]
  by_cases a : l<0 <;> by_cases b : k<0 <;>
    simp [look,a,b,last_axis,power,Crest.flip,pivot,Col.swap,Col.change]

theorem identify (a : Paired (frontCol i k x)) (b : Paired (frontCol j l y))
    (e : output x=output y) : i=j ∧ (k<0 ↔ l<0) := by
  rw [col_change i j k l e] at a
  obtain ⟨u,v⟩ := b.unique a
  unfold power at v
  unfold Crest.flip at u
  simp at u
  split at v <;> exact ⟨by omega,by tauto⟩

theorem different (a : Paired (frontCol i k x)) : output x ≠ output 1 := by
  intro e
  have z : frontCol i k x=origin := by
    rw [col_change i i k k e]
    simp [Crest.flip,power,pivot,frontCol,look,tailCol,axis_matrix,diagonalStep,origin,
      Col.swap,Col.change,exchange_b]
  obtain ⟨_,_,_,_,u,_⟩ := a
  exact u.x.ne (by rw [z]; rfl)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
