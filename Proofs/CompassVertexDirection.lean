import Proofs.CompassVertexLayer

/-! In every order the first nonzero transverse column must point in the same direction. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven Matrix NormalizedReflectionFrame

private theorem rim_slope {f : F2} (h : Related f loop) : D f = D loop := by
  obtain ⟨u,hu,rfl⟩ := h
  have a := (vertex_of_mem hu).base
  have b := D_mul u u⁻¹
  rw [mul_inv_cancel,D_one,a,V_inv a,mul_one,one_mul] at b
  rw [D_mul,D_mul,V_mul,loop_base,a,V_inv a,one_mul,one_mul,mul_one,mul_one,one_mul,add_right_comm,← b,
    zero_add]

theorem rim_column {f : F2} {y z : R} (a : Related f loop) (b : f ∈ H) (h : Eigen f y z) :
    mom 0 y + mom 0 z = 0 := by
  have e : X f 0 0 = T (-2) := index_loop.related loop_mem a
  have t := (rim_slope a).trans loop_slope
  have p : mom 1 (X f 2 1) = -6 := congrArg (fun A : Mat => A 2 1) t
  have q : mom 1 (X f 2 2) = -8 := congrArg (fun A : Mat => A 2 2) t
  have v (i j : Fin 3) : mom 0 (X f i j) = (1:Mat) i j :=
    congrArg (fun A : Mat => A i j) (vertex_of_mem b).base
  have r := congrArg (mom 1) h.2
  simp [(moments_mul _ _).2,e,v,p,q,mom_t] at r
  omega

theorem direction {x : F2} {r y z : R} (hx : V x = 1) (h : Meets x) (hr : r ≠ 0)
    (hy : X x 1 0 = r*y) (hz : X x 2 0 = r*z) : mom 0 y + mom 0 z = 0 := by
  by_cases hm : Moves x
  · obtain ⟨f,g,p,a,_⟩ := ((zero_height hm hx).mp h).generates hm
    have e := eigen_of_intertwine (vertex_of_mem p.left) (vertex_of_mem p.right) hx p.eq
    rw [Eigen,hy,hz] at e
    apply rim_column a p.left
    constructor
    · apply mul_left_cancel₀ hr
      linear_combination e.1
    · apply mul_left_cancel₀ hr
      linear_combination e.2
  · simp [Moves,hy,hz,hr] at hm
    simp [hm.1,hm.2]

theorem Layer.trivial {x : F2} {n : ℕ} {A : Mat} (h : Layer x n A)
    (ha : A 1 0 + A 2 0 ≠ 0) : ¬ Meets x := by
  intro t
  obtain ⟨r,hr,y,z,hy,hz,p,q⟩ := h.column
  exact ha (by rw [← p,← q,direction h.base t hr hy hz])

end
end Burau4.Compass.Signal.Band.Spectrum
