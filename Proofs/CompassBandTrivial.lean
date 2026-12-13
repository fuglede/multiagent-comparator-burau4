import Proofs.CompassBandIntersection

/-! Trivial intersection of the two-level matrix group with a transverse conjugate. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven Matrix NormalizedReflectionFrame

theorem form_det (f : F2) :
    folded f ∈ isometries ∧ (folded f).val.det = 1 := by
  have he : folded f = odd f * odd 1 := by
    rw [odd,odd,map_one,one_mul,mul_assoc,swap_square,mul_one]
  rw [he]
  refine ⟨isometries.mul_mem (odd_isometry _) (odd_isometry _),?_⟩
  rw [Units.val_mul,Matrix.det_mul,odd_det,odd_det,neg_mul_neg,one_mul]

private theorem recover_twist (f : R) : twist (twist f) = f := by
  induction f using LaurentPolynomial.induction_on with
  | h_C a =>
    have hc : LaurentPolynomial.C a = (a : R) := by simp
    rw [hc,map_intCast,map_intCast]
  | h_add h g => rw [map_add,map_add,h,g]
  | h_C_mul_T n a ih => rw [T_add,← mul_assoc,map_mul,map_mul,ih,xt,map_neg,xt,neg_neg]
  | h_C_mul_T_Z n a ih =>
    rw [sub_eq_add_neg,T_add,← mul_assoc,map_mul,map_mul,ih,xu,map_neg,xu,neg_neg]

theorem trace_test (f : F2) (h : (X f).trace = 3) : folded f = 1 := by
  obtain ⟨a,b⟩ := form_det f
  apply (Pivot.trace_three a b).mp
  have he := congrArg twist h
  simpa only [X,Matrix.trace_fin_three,Matrix.map_apply,map_add,map_ofNat,recover_twist] using he

theorem det_X (f : F2) : (X f).det = 1 := by
  have he := congrArg twist (form_det f).2
  rw [RingHom.map_det,map_one] at he
  exact he

theorem plane_trace {f : F2} {u v : R} (a : Vertex f)
    (h : Eigen f u v) (he : X f 0 0 = 1) (hn : u ≠ 0 ∨ v ≠ 0) : folded f = 1 := by
  have hd := det_X f
  simp [Matrix.det_fin_three,a.top.1,a.top.2,he] at hd
  unfold Eigen at h
  rw [he,mul_one,mul_one] at h
  obtain ⟨b,c⟩ := h
  apply trace_test
  rw [Matrix.trace_fin_three,he]
  apply sub_eq_zero.mp
  rcases hn with hn|hn
  · apply mul_left_cancel₀ hn
    rw [mul_zero]
    linear_combination u*hd - (X f 2 2-1)*b + X f 1 2*c
  · apply mul_left_cancel₀ hn
    rw [mul_zero]
    linear_combination v*hd - (X f 1 1-1)*c + X f 2 1*b

theorem trivial {f g x : F2} (a : Vertex f) (b : Vertex g) (hx : V x = 1)
    (ht : D x 1 0 + D x 2 0 ≠ 0) (he : X f * X x = X x * X g) : folded f = 1 := by
  have h := eigen_of_intertwine a b hx he
  have hu : mom 0 (X x 1 0) = 0 := congrArg (fun M : Mat => M 1 0) hx
  have hv : mom 0 (X x 2 0) = 0 := congrArg (fun M : Mat => M 2 0) hx
  apply plane_trace a h (scalar_one a h hu hv ht)
  change mom 1 (X x 1 0) + mom 1 (X x 2 0) ≠ 0 at ht
  by_contra! h
  simp [h.1,h.2] at ht

end
end Burau4.Compass.Signal.Band
