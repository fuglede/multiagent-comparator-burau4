import Proofs.CompassSpecial

/-! A zero corner is equivalent to inverting the product US by
conjugation. -/
namespace Burau4.Compass
open LaurentPolynomial ReflectionWords NormalizedReflectionFrame
noncomputable section

def pair := eval [some false,none]

theorem pair_inv : pair⁻¹ = eval [none,some false] := by
  have inv (i : Color) : (reflection i)⁻¹ = reflection i :=
    (mul_eq_one_iff_eq_inv'.mp (by rw [← pow_two,reflection_square])).symm
  simp only [pair,ReflectionWords.eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,mul_inv_rev,inv]

theorem pair_val : pair.val = Matrix.diagonal ![u,z,1] := by
  have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
  simp [pair,ReflectionWords.eval,reflection_U,hs]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

theorem pair_inv_val : pair⁻¹.val = Matrix.diagonal ![z,u,1] := by
  have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
  rw [pair_inv]
  simp [ReflectionWords.eval,reflection_U,hs]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

theorem conjugate_pair {l : List Bool} (h : pencil l 0 0 = 0) :
    mirror l * pair = pair⁻¹ * mirror l := by
  obtain ⟨hc,hd⟩ := plane_column h
  obtain ⟨he,hf⟩ := plane_swap h
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,pair_val,pair_inv_val]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [plane_row h,hc,hd,he,hf,mul_comm]

private theorem ray_mul (l : List Bool) (D : M) (i : Fin 3) :
    (ray l * D) i 0 = ray l i 0 * D 0 0 := by
  simp [ray,axisM,pick,Matrix.mul_apply,Fin.sum_univ_three]

theorem corner_of_conjugate {l : List Bool}
    (h : mirror l * pair = pair⁻¹ * mirror l) : pencil l 0 0 = 0 := by
  have he := congrArg Units.val h
  rw [Units.val_mul,Units.val_mul,pair_val,pair_inv_val] at he
  have hz : u ≠ z := by
    intro e
    have hh := congrArg degree e
    rw [u,z,t,(TurnDegrees.ends_T (-1)).neg.hi,(TurnDegrees.ends_T 1).neg.hi] at hh
    exact (by decide : (-1 : ℤ) ≠ 1) (WithBot.coe_injective hh)
  have hu : u ≠ 1 := by intro e; have := uz; rw [e,one_mul] at this; exact hz (e.trans this.symm)
  have h0 : (mirror l).val 0 0 = 0 := by
    have e := congrArg (fun Z : M => Z 0 0) he
    simp [mul_comm z] at e
    exact e.resolve_left hz
  have h2 : (mirror l).val 2 0 = 0 := by
    have e := congrArg (fun Z : M => Z 2 0) he
    simp at e
    exact (mul_eq_zero.mp (show (mirror l).val 2 0 * (u-1) = 0 by rw [mul_sub,e,mul_one,sub_self])).resolve_right
      (sub_ne_zero.mpr hu)
  obtain ⟨D,hD⟩ := outer_ray l
  have h0' := congrArg (fun Z : M => Z 0 0) hD
  have h2' := congrArg (fun Z : M => Z 2 0) hD
  simp only [Matrix.sub_apply,h0,h2,ray_mul,sub_zero] at h0' h2'
  have hr := (mul_eq_zero.mp (show ray l 2 0 * D 0 0 = 0 from h2'.symm)).resolve_right
    (right_ne_zero_of_mul_eq_one h0'.symm)
  have hh := congrArg (fun Z : M => Z 2 0) (column_ray l)
  simp [frame,Matrix.mul_apply,Fin.sum_univ_three,embedCol,column,hr,
    left_ne_zero_of_mul_eq_one zu] at hh
  exact incl_injective (hh.trans (map_zero incl).symm)

end
end Burau4.Compass
