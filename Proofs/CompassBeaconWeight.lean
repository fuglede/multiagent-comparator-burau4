import Proofs.CompassBeaconCeiling

/-! A first moment counts signed commutators in any product of their conjugates. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {x y : F2} {k l : ℤ}

def fixed : Fin 3 → ℤ := ![1,1,-1]

theorem fixed_V (x : F2) : V x *ᵥ fixed=fixed := by
  obtain ⟨j,h⟩ := power_value x
  rw [h,crossing_matrix]
  funext i
  fin_cases i <;> simp [fixed,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

def Weight (x : F2) (k : ℤ) := V x=1 ∧ (D x *ᵥ fixed) 0= -2*k

theorem square_weight (x : F2) : Weight (square x) 1 := by
  have v : V (square x)=1 := by
    rw [square,V_mul,V_mul,loop_base,mul_one,← V_mul,mul_inv_cancel,V_one]
  have s : D (square x)=V x*D loop*V x⁻¹ := by
    have e := D_mul x x⁻¹
    rw [mul_inv_cancel,D_one] at e
    rw [square,D_mul,D_mul,V_mul,loop_base,mul_one,mul_one,add_mul,
      add_right_comm,← e,zero_add]
  have t : D loop *ᵥ fixed=(-2:ℤ) • fixed := by
    rw [loop_slope]; funext i; fin_cases i <;> decide
  refine ⟨v,?_⟩
  rw [s,← mulVec_mulVec,fixed_V,← mulVec_mulVec,t,mulVec_smul,fixed_V]
  decide

theorem weight_one : Weight 1 0 := by simp [Weight,V_one,D_one]

theorem Weight.mul (u : Weight x k) (v : Weight y l) : Weight (x*y) (k+l) := by
  refine ⟨by rw [V_mul,u.1,v.1,one_mul],?_⟩
  rw [D_mul,u.1,v.1,mul_one,one_mul,add_mulVec,Pi.add_apply,u.2,v.2,mul_add]

theorem Weight.inv (u : Weight x k) : Weight x⁻¹ (-k) := by
  have v : V x⁻¹=1 := by rw [← one_mul (V _),← u.1,← V_mul,mul_inv_cancel,V_one,u.1]
  have t := D_mul x x⁻¹
  rw [mul_inv_cancel,D_one,u.1,v,one_mul,mul_one] at t
  refine ⟨v,?_⟩
  rw [show D x⁻¹= -D x from eq_neg_of_add_eq_zero_right t.symm,neg_mulVec,Pi.neg_apply,u.2]
  ring

theorem weight_power (x : F2) (k : ℤ) : Weight (square x^k) k := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero]; exact weight_one
  | succ k ih => rw [zpow_add_one]; exact ih.mul (square_weight x)
  | pred k ih => rw [zpow_sub_one]; exact ih.mul (square_weight x).inv

theorem Weight.unique (a : Weight x k) (b : Weight y l) (e : X x=X y) : k=l := by
  have t := a.2
  rw [show D x=D y by rw [D,e]; rfl,b.2] at t
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
