import Proofs.CompassPolePlane

/-! A test for an arbitrary conjugated vertex word, using all nine entries at the sixth root. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open scoped Cusp

theorem plane_rigid {x u : F2} {m n : ℤ} (h : u ∈ H) (e : X u 0 0 = T (-m))
    (he : m%2=0) (hn : external x n)
    (a : ∀ i, Z x n i 0 = (Z u m * Z x n) i 0) : Z u m = 1 := by
  have v := plane_data h e
  obtain ⟨h₁,h₂⟩ := plane_star h e he
  have g : Cusp.conj (Z x n 1 0)*Z x n 1 0 - Cusp.conj (Z x n 2 0)*Z x n 2 0 ≠ 0 := by
    intro ht
    apply hn
    linear_combination length_one x n - ht
  have b := a 1
  have c := a 2
  simp only [Matrix.mul_apply,Fin.sum_univ_three,v.side.1,v.side.2,zero_mul,zero_add] at b c
  have d := congrArg Cusp.conj c
  rw [map_add,map_mul,map_mul,h₁,h₂] at d
  have e₁ : Z u m 1 1 = 1 := by
    apply mul_left_cancel₀ g
    linear_combination -Cusp.conj (Z x n 1 0)*b + Z x n 2 0*d
  have e₂ : Z u m 1 2 = 0 := by
    apply mul_left_cancel₀ g
    linear_combination Cusp.conj (Z x n 2 0)*b - Z x n 1 0*d
  have e₃ : Z u m 2 1 = 0 := star_zero (h₂.trans e₂)
  have e₄ : Z u m 2 2 = 1 := by
    rw [← conjugate_twice (Z u m 2 2),h₁,e₁,map_one]
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [v.corner,v.top.1,v.top.2,v.side.1,v.side.2,e₁,e₂,e₃,e₄]

theorem vertex_conjugate {x u : F2} {m n : ℤ} (h : u ∈ H) (e : X u 0 0 = T (-m))
    (he : m%2=0) (tx : Tag x n) (hn : external x n)
    (ha : accepts (vec (x⁻¹*u*x))) : Z u m = 1 := by
  have v := plane_data h e
  have hr : Z x n 0 0 = Z (u*x) (m+n) 0 0 := by
    rw [Z_mul]
    simp [Matrix.mul_apply,Fin.sum_univ_three,v.corner,v.top.1,v.top.2]
  rw [mul_assoc] at ha
  have a := equal_column tx ((tag_vertex h e).mul tx) ha hr hn
  rw [Z_mul] at a
  exact plane_rigid h e he hn a

theorem matched_zero {i k : ℤ} {u : F2} (hi : i≠0) (ho : i≠1) (hk : k≠0)
    (h : u ∈ H) (hn : external (generator i (-k)) (rate i (-k)))
    (ha : accepts (vec (generator i k*u*generator i (-k)))) :
    ∃ m : ℤ, X u 0 0 = T (-m) ∧ m%2=0 ∧ Z u m = 1 := by
  obtain ⟨p,q,d⟩ := inner_correct h
  have f := matched_test hi ho hk (bridge_test d ha)
  have hm : (p-q)%2 = 0 := by
    rw [obstruction] at f
    rw [show 2*(2*i-1)*(p+q) = 2*((2*i-1)*(p+q)) by ring] at f
    omega
  obtain ⟨t,ht⟩ := scalar (vertex_of_mem h)
  have he := d.top
  simp [D,slope,ht,mom_t,innerStats] at he
  have ht' : t%2=0 := by omega
  refine ⟨t,ht,ht',vertex_conjugate h ht ht' (tag_gen _ _) hn ?_⟩
  rwa [show (generator i (-k))⁻¹ = generator i k by simp [generator,mul_assoc]]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
