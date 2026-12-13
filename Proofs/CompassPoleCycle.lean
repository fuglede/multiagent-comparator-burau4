import Proofs.CompassPoleCentral

/-! At the sixth root, both generators have order dividing six. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def b6 : Cusp.M := !![0,-2,-(2-Cusp.s);1,0,0;0,1+Cusp.s,2]

theorem b6_eq : Z crossGen 0 = b6 := by
  have hs : atSix Sides.S = -1 := by
    simp only [Sides.S,map_add,map_neg,at_pos,at_neg]; ring
  have p : atSix P = 2 := by rw [P,map_sub,map_one,hs]; ring
  have b : atSix (B 0) = -(2-Cusp.s) := by
    simp only [B,T_zero,one_mul,map_mul,hs,map_add,map_one,at_neg]; ring
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [Z,mult_zero,b6,cross_X.1,refl,exch,b,p,C',at_pos]

theorem plain_mul (x y : F2) : Z (x*y) 0 = Z x 0 * Z y 0 := by
  simpa only [add_zero] using Z_mul x y 0 0

theorem plain_one : Z 1 0 = 1 := by simp [Z,X_one,mult_zero]

theorem plain_pow (x : F2) (n : ℕ) : Z (x^n) 0 = (Z x 0)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,plain_one]
  | succ n ih => rw [pow_succ,pow_succ,plain_mul,ih]

theorem cross_period : Z (crossGen^(6:ℤ)) 0 = 1 := by
  rw [zpow_ofNat,plain_pow,b6_eq]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem plain_periodic {x : F2} (he : Z (x^(6:ℤ)) 0 = 1) (i : ℤ) :
    Z (x^i) 0 = Z (x^(i%6)) 0 := by
  have h (j : ℤ) : Z ((x^(6:ℤ))^j) 0 = 1 := by
    induction j using Int.induction_on with
    | zero => rw [zpow_zero,plain_one]
    | succ n ih => rw [zpow_add_one,plain_mul,he,ih,mul_one]
    | pred n ih =>
      have u := Z_cancel (x^(6:ℤ)) 0
      rw [neg_zero,he,mul_one] at u
      rw [zpow_sub_one,plain_mul,u,ih,mul_one]
  conv_lhs => rw [← Int.emod_add_mul_ediv i 6,zpow_add,zpow_mul,plain_mul,h,mul_one]

theorem mult_residue (k : ℤ) : mult k = ↑(ζ^(k%6)) := by
  rw [mult,atSix,eval₂_T]
  have h : ζ^(6:ℤ) = 1 := by decide
  conv_lhs => rw [← Int.emod_add_mul_ediv k 6,zpow_add,zpow_mul,h,one_zpow,mul_one]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
