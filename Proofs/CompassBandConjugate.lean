import Proofs.CompassBandFrame

/-! The derivative of the conjugate of A by the jth power of B. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame Seven Matrix

def generator (j k : ℤ) := crossGen^(-j) * axisGen^k * crossGen^j
def refl : M := !![1,0,0;0,-P,B 0;0,C' 0,P]
def exch : M := !![0,1,0;1,0,0;0,0,1]

theorem cross_X : X crossGen = exch * refl ∧ X crossGen⁻¹ = refl * exch := by
  have he : E.val.map twist = refl := by
    have hu := atom_twisted 0
    simp only [atom,neg_zero,zpow_zero,one_mul,mul_one] at hu
    rw [hu]
    simp only [refl,P,neg_sub,neg_zero,B,C',Sides.S]
  have hs : swap.val.map twist = exch := by
    change exch.map twist = _
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [exch]
  have hh : folded crossGen = swap * E := by rw [E,← mul_assoc,swap_square,one_mul]; rfl
  constructor
  · rw [X,hh,Units.val_mul,Matrix.map_mul,hs,he]
  · rw [X,map_inv,hh,_root_.mul_inv_rev,E_inv,swap_inv,Units.val_mul,Matrix.map_mul,he,hs]

def L : Mat := !![0,-3,-4;1,0,0;0,2,3]
def Linv : Mat := !![0,1,0;-3,0,-4;2,0,3]

theorem cross_V : V crossGen = L ∧ V crossGen⁻¹ = Linv := by
  have he : value refl = !![1,0,0;0,-3,-4;0,2,3] := by
    have hb : mom 0 (B 0) = -4 := by
      simp [B,Sides.S,(moments_mul _ _).1,mom_t,m_zero]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [value,refl,hb,massP,C',mom_t,m_zero]
  have hs : value exch = !![0,1,0;1,0,0;0,0,1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [value,exch,m_zero]
  constructor
  · rw [V,cross_X.1,value_mul,hs,he]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  · rw [V,cross_X.2,value_mul,hs,he]
    ext i j; fin_cases i <;> fin_cases j <;> decide

theorem gen_value (j k : ℤ) : V (generator j k) = 1 := by
  rw [generator,V_mul,V_mul,axis_value,mul_one,← V_mul,← zpow_add,neg_add_cancel,zpow_zero,V_one]

theorem gen_slope (j k : ℤ) :
    D (generator j k) = V (crossGen^(-j)) * J0 k * V (crossGen^j) := by
  have h := D_mul (crossGen^(-j)) (crossGen^j)
  rw [← zpow_add,neg_add_cancel,zpow_zero,D_one] at h
  rw [generator,D_mul,D_mul,V_mul,axis_value,axis_slope,mul_one,mul_one,
    add_mul,add_comm (_ * V _),add_assoc,← h,add_zero]

end
end Burau4.Compass.Signal.Band
