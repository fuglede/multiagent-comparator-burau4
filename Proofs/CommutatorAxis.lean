import Proofs.NormalizedReflectionFrame

/-! The normalized folded commutator is a scalar plus a rank-one term. -/

namespace Burau4.CommutatorAxis

open Matrix LaurentPolynomial NormalizedReflectionFrame

noncomputable section

private abbrev u : R := T (-1)
private abbrev s : R := LaurentNorm.s

private theorem tu : t*u = 1 := by
  change T 1 * T (-1) = (1 : R)
  rw [← T_add]
  rfl

/-- The rank-one term before its scalar coefficient. Its image is the
line spanned by `![-s*u, 0, 1]`. -/
def axisTerm : M := !![s,0,-s*u;0,0,0;-t,0,1]

private theorem axis_square : axisTerm * axisTerm = (s+1) • axisTerm := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [axisTerm, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | (solve | ring) | linear_combination s * tu

private abbrev a : F := FreeGroup.of false
private abbrev b : F := FreeGroup.of true

private theorem odd_entry : (odd (b*a)).val =
    !![-t*(s-1),0,s*(1-u);0,-u,0;-t*(1-t),0,1-s] := by
  simp only [odd, map_mul, folded, FreeGroup.lift_apply_of, Units.val_mul]
  change ((!![0,1,0;1,0,0;0,0,1] : M) *
      !![1,0,0;0,s-1,s*(1-u);0,1-t,-(s-1)]) *
    Matrix.diagonal ![-u,-t,1] * !![0,1,0;1,0,0;0,0,1] = _
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct] <;> ring

private theorem odd_decomposition : (odd (b*a)).val = -u • (1 : M) + (1-t) • axisTerm := by
  rw [odd_entry]
  have hs : s = t+u := rfl
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [axisTerm, hs] <;>
    first | (solve | ring) | linear_combination -(t+u) * tu

private theorem scalar_factor :
    2 * (-u) * (1-t) + (1-t)^2 * (s+1) = (t-1)*(1+t^3)*u := by
  have h : (1-t)*(s+1) = u-t^2 := by
    change (1-t)*(t+u+1) = u-t^2
    linear_combination -tu
  have h₃ : t^3*u = t^2 := by linear_combination t^2 * tu
  calc
    _ = (1-t)*(-2*u + (1-t)*(s+1)) := by ring
    _ = (t-1)*(u+t^2) := by rw [h]; ring
    _ = _ := by rw [mul_assoc, add_mul, one_mul, h₃]

/-- The normalized matrix of `b a b⁻¹ a⁻¹` is a scalar plus an explicit
rank-one term, over the full integral Laurent ring. -/
theorem folded_commutator :
    (folded (b*a*b⁻¹*a⁻¹)).val =
      u^2 • (1 : M) + ((t-1)*(1+t^3)*u) • axisTerm := by
  have h : b*a*b⁻¹*a⁻¹ = (b*a) * invertGenerators (b*a) := by
    simp only [map_mul, invertGenerators, FreeGroup.lift_apply_of]
    group
  rw [h, folded_half_turn, pow_two, Units.val_mul, odd_decomposition]
  have hcoeff : (-u)*(1-t) + (1-t)*(-u) + (1-t)*((1-t)*(s+1)) =
      (t-1)*(1+t^3)*u := by rw [← scalar_factor]; ring
  rw [← hcoeff]
  conv_lhs => rw [add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, axis_square,
    add_smul]
  rw [show (-u)*(-u) = u^2 by ring]
  have hs : ((1-t)*(1-t)) • (s • axisTerm + (1 : R) • axisTerm) =
      ((1-t)*((1-t)*(s+1))) • axisTerm := by
    rw [← add_smul, smul_smul, mul_assoc]
  simp only [add_assoc, hs]
  rw [add_left_comm (((1-t)*(-u)) • axisTerm)]

end

end Burau4.CommutatorAxis
