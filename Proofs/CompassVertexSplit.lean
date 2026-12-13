import Proofs.CompassVertexPaired

/-! A monomial eigenvalue on the plane forces a two-term Laurent trace. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven Matrix

def plane (A : M) : R := A 1 1 + A 2 2

structure Split (f : F2) (k p : ℤ) : Prop where
  line : X f 0 0 = T (-k)
  trace : plane (X f) = T p + T (k-p)

theorem scalar {f : F2} (h : Vertex f) : ∃ k : ℤ, X f 0 0 = T (-k) := by
  obtain ⟨m,n,e,_⟩ := h.data
  exact ⟨m-n,by rw [e,show -(m-n) = -m+n by omega]⟩

theorem plane_det {f : F2} {k : ℤ} (h : Vertex f) (e : X f 0 0 = T (-k)) :
    X f 1 1 * X f 2 2 - X f 1 2 * X f 2 1 = T k := by
  have hd := det_X f
  simp [Matrix.det_fin_three,h.top.1,h.top.2,e] at hd
  have hu : (T (-k) : R)*T k = 1 := by rw [← T_add,neg_add_cancel,T_zero]
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hu)
  rw [hu]
  linear_combination hd

theorem of_eigen {f : F2} {k p : ℤ} {u v : R} (h : Vertex f) (e : X f 0 0 = T (-k))
    (h₁ : X f 1 1*u + X f 1 2*v = u*T p) (h₂ : X f 2 1*u + X f 2 2*v = v*T p)
    (hn : u ≠ 0 ∨ v ≠ 0) : Split f k p := by
  refine ⟨e,?_⟩
  have hd := plane_det h e
  have hu : (T p : R) * T (k-p) = T k := by rw [← T_add,add_sub_cancel]
  have hp : (T p : R) ≠ 0 := by
    intro hz
    have := (top_T p).first
    simp [hz] at this
  unfold plane
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ hp
  rcases hn with hn|hn
  · apply mul_left_cancel₀ hn
    rw [mul_zero,mul_zero]
    linear_combination u*hd - u*hu - (X f 2 2-T p)*h₁ + X f 1 2*h₂
  · apply mul_left_cancel₀ hn
    rw [mul_zero,mul_zero]
    linear_combination v*hd - v*hu - (X f 1 1-T p)*h₂ + X f 2 1*h₁



theorem line_ne {f : F2} (h : Vertex f) : X f 0 0 ≠ 0 := by
  have he : mom 0 (X f 0 0) = 1 := congrArg (fun A : Mat => A 0 0) h.base
  intro hz
  simp [hz] at he

theorem line_eq {f g x : F2} (a : Vertex f) (b : Vertex g) (hn : X x 0 0 ≠ 0)
    (he : X f * X x = X x * X g) : X f 0 0 = X g 0 0 := by
  have h := congrArg (fun A : M => A 0 0) he
  simp [Matrix.mul_apply,Fin.sum_univ_three,a.top.1,a.top.2,b.side.1,b.side.2] at h
  rw [mul_comm (X f 0 0)] at h
  exact mul_left_cancel₀ hn h

theorem trace_eq {f g x : F2} (he : X f * X x = X x * X g) :
    (X f).trace = (X g).trace := by
  have hi : X x * X x⁻¹ = 1 := by rw [← X_mul,mul_inv_cancel,X_one]
  have hj : X x⁻¹ * X x = 1 := by rw [← X_mul,inv_mul_cancel,X_one]
  have h : X f = X x * X g * X x⁻¹ := by rw [← he,mul_assoc,hi,mul_one]
  rw [h,trace_mul_comm,← mul_assoc,hj,one_mul]

theorem Split.transfer {f g x : F2} {k p : ℤ} (a : Vertex f) (b : Vertex g)
    (h : Split f k p) (hn : X x 0 0 ≠ 0) (he : X f * X x = X x * X g) : Split g k p := by
  have e := line_eq a b hn he
  refine ⟨e.symm.trans h.line,?_⟩
  have ht := trace_eq he
  rw [Matrix.trace_fin_three,Matrix.trace_fin_three,e,add_assoc,add_assoc] at ht
  exact (add_left_cancel ht).symm.trans h.trace

theorem Split.of_related {f g : F2} {k p : ℤ} (a : f ∈ H) (b : g ∈ H)
    (h : Split f k p) (r : Related f g) : Split g k p := by
  obtain ⟨x,hx,rfl⟩ := r
  exact h.transfer (vertex_of_mem a) (vertex_of_mem b) (line_ne (vertex_of_mem hx))
    (by rw [← X_mul,inv_mul_cancel_right,X_mul])
end
end Burau4.Compass.Signal.Band.Spectrum
