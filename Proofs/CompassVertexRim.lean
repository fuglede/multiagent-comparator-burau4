import Proofs.CompassVertexPeel

/-! The peripheral centralizer specializes to the identity. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Matrix

def Rim (x : F2) := ∃ u ∈ H, ∃ v ∈ H,
  X loop * X (u⁻¹*x*v) = X (u⁻¹*x*v) * X loop

theorem loop_base : V loop = 1 := (vertex_of_mem loop_mem).base

theorem loop_slope : D loop = !![-2,0,0; 0,10,12; 0,-6,-8] := by
  have he : D (color false) = J0 1 := by rw [← axis_slope,zpow_one]; rfl
  have ht : D (color true) = Linv * J0 (-1) * L := by
    change D (generator 1 (-1)) = _
    rw [gen_slope,zpow_one,zpow_neg_one,cross_V.1,cross_V.2]
  rw [loop,D_mul,(vertex_of_mem (color_mem false)).base,(vertex_of_mem (color_mem true)).base,
    he,ht,one_mul,mul_one]
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem commute_base {x : F2} (hx : X loop * X x = X x * X loop) : V x = 1 := by
  have h := congrArg slope hx
  rw [← X_mul,← X_mul] at h
  change D (loop*x) = D (x*loop) at h
  rw [D_mul,D_mul,loop_base,mul_one,one_mul,add_comm (D x),loop_slope] at h
  obtain ⟨j,hj⟩ := power_value x
  have he := congrArg (fun A : Mat => A 2 0) (add_right_cancel h)
  simp [hj,Matrix.mul_apply,Fin.sum_univ_three] at he
  have hb := (bottom_row j).1
  unfold bottom at hb
  rw [hj,show j=0 by omega,powerB,zpow_zero,V_one]

theorem Rim.base {x : F2} (h : Rim x) : V x = 1 := by
  obtain ⟨u,hu,v,hv,he⟩ := h
  simpa only [V_mul,(vertex_of_mem (H.inv_mem hu)).base,(vertex_of_mem hv).base,
    one_mul,mul_one] using commute_base he

theorem Edge.zero {x : F2} (h : Edge x) : X x 0 0 = 0 := by
  obtain ⟨u,hu,v,hv,i,hi,he⟩ := h
  have a := vertex_of_mem hu
  have b := vertex_of_mem hv
  have c : X (crossGen ^ i) 0 0 = 0 := by
    rcases hi with rfl|rfl <;> simp [cross_X.1,cross_X.2,exch,refl]
  rw [he,X_mul,X_mul]
  simp [Matrix.mul_apply,Fin.sum_univ_three,a.top.1,a.top.2,b.side.1,b.side.2,c]

end
end Burau4.Compass.Signal.Band.Spectrum
