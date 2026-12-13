import Proofs.CompassBandThird

/-! Integral shears and the change to stair labels in the abstract folding group. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame Nielsen

def shear (m : ℤ) : F →* F :=
  FreeGroup.lift fun d : Bool => if d then axisGen^(-m) * crossGen else axisGen

theorem shear_a (m : ℤ) : shear m axisGen = axisGen := FreeGroup.lift_apply_of
theorem shear_b (m : ℤ) : shear m crossGen = axisGen^(-m) * crossGen := FreeGroup.lift_apply_of

theorem shear_zero : shear 0 = MonoidHom.id F := by
  apply FreeGroup.ext_hom; intro i
  cases i <;> simp [shear,axisGen,crossGen]

theorem shear_add (m n : ℤ) : shear (m+n) = (shear m).comp (shear n) := by
  apply FreeGroup.ext_hom; intro i
  cases i
  · change shear (m+n) axisGen = shear m (shear n axisGen)
    rw [shear_a,shear_a,shear_a]
  · change shear (m+n) crossGen = shear m (shear n crossGen)
    rw [shear_b,shear_b,map_mul,map_zpow,shear_a,shear_b,← mul_assoc,← zpow_add]
    rw [show -(m+n) = -n + -m by omega]

theorem shear_injective (m : ℤ) : Function.Injective (shear m) := by
  have he (x : F) : shear (-m) (shear m x) = x := by
    rw [← MonoidHom.comp_apply,← shear_add,neg_add_cancel,shear_zero]; rfl
  exact Function.LeftInverse.injective he

theorem shear_kernel (m : ℤ) (x : F) :
    rho (foldFree (shear m x)) = 1 ↔ rho (foldFree x) = 1 := by
  have hp : shear 1 = Move.leftMultiplySecondInverse.substitute := by
    apply FreeGroup.ext_hom; intro i
    cases i <;> simp [shear,Move.image,axisGen,crossGen]
  have hn : shear (-1) = Move.leftMultiplySecond.substitute := by
    apply FreeGroup.ext_hom; intro i
    cases i <;> simp [shear,Move.image,axisGen,crossGen]
  induction m using Int.induction_on with
  | zero => rw [shear_zero]; rfl
  | succ n ih =>
    rw [add_comm,shear_add,MonoidHom.comp_apply,hp]
    exact (reword_ker [.leftMultiplySecondInverse] _).trans ih
  | pred n ih =>
    rw [sub_eq_add_neg,add_comm,shear_add,MonoidHom.comp_apply,hn]
    exact (reword_ker [.leftMultiplySecond] _).trans ih

def exchange := Move.swapBasis.substitute

theorem exchange_a : exchange axisGen = crossGen := by simp [exchange,axisGen,crossGen,Move.image]
theorem exchange_b : exchange crossGen = axisGen := by simp [exchange,axisGen,crossGen,Move.image]

theorem exchange_injective : Function.Injective exchange := by
  have he : exchange.comp exchange = MonoidHom.id F := by
    apply FreeGroup.ext_hom; intro i
    cases i <;> simp [exchange,Move.image]
  apply Function.LeftInverse.injective (g := exchange)
  intro x
  rw [← MonoidHom.comp_apply,he]; rfl

def plain : Walk → F
  | [] => 1
  | (i,true)::l => axisGen^(-i) * crossGen⁻¹ * axisGen^i * plain l
  | (i,false)::l => axisGen^(-i) * crossGen * axisGen^i * plain l

def label : Walk → Walk
  | [] => []
  | (i,true)::l => (i+2*(count l).a,true)::label l
  | (i,false)::l => (-i+2*(count l).a,false)::label l

theorem plain_eq (w : Walk) :
    Signal.embed (FreeGroup.mk w) = axisGen^(2*(count w).a) * plain (label w) := by
  induction w with
  | nil => change Signal.embed 1 = axisGen^(2*(0:ℤ)) * 1; simp
  | cons p w ih =>
    obtain ⟨i,_|_⟩ := p
    · rw [mk_neg,map_mul,map_inv,embed_of,mul_inv_rev,mul_inv_rev,inv_inv,← zpow_neg,
        ih,label,plain,count]
      simp only [down,← mul_assoc,← zpow_add]
      rw [show 2*((count w).a-i) + -(-i+2*(count w).a) = -i by omega,zpow_add,← mul_assoc]
    · rw [mk_pos,map_mul,embed_of,ih,label,plain,count]
      simp only [up,← mul_assoc,← zpow_add]
      rw [show 2*(i+(count w).a) + -(i+2*(count w).a) = i by omega,zpow_add,← mul_assoc]

end
end Burau4.Compass.Signal.Band
