import Proofs.CompassBeaconRigidity

/-! The transported pole is constant modulo the fourth cyclotomic polynomial. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

open Middle
variable {x y : F2}

def Special (v : Vec) := Sides.S ∣ v 0 ∧ Sides.S ∣ v 1 ∧ Sides.S ∣ v 2-1

theorem Special.mirror {v : Vec} (a : Special v) : Special (refl *ᵥ v) := by
  have b : Sides.S ∣ B 0 := by rw [B,T_zero,one_mul]; exact dvd_mul_right _ _
  have u : Sides.S ∣ P*v 2-1 := by
    rw [P,sub_mul,one_mul,sub_right_comm]
    exact dvd_sub a.2.2 (dvd_mul_right _ _)
  simp [Special,refl,mulVec,dotProduct,Fin.sum_univ_three]
  refine ⟨a.1,dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right a.2.1 _)) (dvd_mul_of_dvd_left b _),?_⟩
  rw [add_sub_assoc]
  exact dvd_add (dvd_mul_of_dvd_right a.2.1 _) u

theorem Special.swap {v : Vec} (a : Special v) : Special (exch *ᵥ v) := by
  simp [Special,exch,mulVec,dotProduct,Fin.sum_univ_three]
  exact ⟨a.2.1,a.1,a.2.2⟩

theorem Special.axis {v : Vec} (a : Special v) (k : ℤ) :
    Special (X (axisGen^k) *ᵥ v) := by
  simp [Special,axis_matrix,diagonalStep,mulVec_diagonal]
  exact ⟨dvd_mul_of_dvd_left a.1 _,dvd_mul_of_dvd_left a.2.1 _,a.2.2⟩

theorem special_mul (x : F2) (v : Vec) (e : Special v) : Special (X x *ᵥ v) := by
  induction x using FreeGroup.induction_on generalizing v with
  | one => rwa [X_one,one_mulVec]
  | of d =>
    cases d
    · simpa only [zpow_one,axisGen] using e.axis 1
    change Special (X crossGen *ᵥ v)
    rw [cross_X.1,← mulVec_mulVec]
    exact e.mirror.swap
  | inv_of d _ =>
    cases d
    · simpa only [zpow_neg_one,axisGen] using e.axis (-1)
    change Special (X crossGen⁻¹ *ᵥ v)
    rw [cross_X.2,← mulVec_mulVec]
    exact e.swap.mirror
  | mul x y a b => rw [X_mul,← mulVec_mulVec]; exact a _ (b _ e)

theorem link_special (x y : F2) : Sides.S ∣ link x y-1 := by
  have a := special_mul (x⁻¹*y) pole (by simp [Special,pole])
  rw [link_eq,probe]
  change Sides.S ∣ normal ⬝ᵥ point (x⁻¹*y)-1
  simp [normal,dotProduct,Fin.sum_univ_three]
  rw [add_sub_assoc]
  exact dvd_add a.2.1 a.2.2

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
