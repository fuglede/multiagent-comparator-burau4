import Proofs.CompassGateOrder

/-! Normalize the endpoints of a counterexample to the order test. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


theorem strip_left {x y : F2} (h : Left x) (t : zero (x*y)) : zero y := by
  let g := crossGen⁻¹*x*crossGen
  have v := vertex_of_mem (show g∈H from h)
  have e : X g 0 0 ≠ 0 := nonzero_of_base v.base
  rw [zero,show x=crossGen*g*crossGen⁻¹ by unfold g; group,X_mul,X_mul,X_mul,
    cross_X.1,cross_X.2] at t
  simpa [zero,Matrix.mul_apply,Fin.sum_univ_three,exch,refl,Matrix.vecMul,dotProduct,
    v.top.1,v.top.2,e] using t

theorem strip_right {x y : F2} (h : y ∈ H) (t : zero (x*y)) : zero x := by
  have v := vertex_of_mem h
  have e := nonzero_of_base v.base
  simpa [zero,X_mul,Matrix.mul_apply,Fin.sum_univ_three,v.side.1,v.side.2,e] using t

structure Trimmed (w : Walk) : Prop where
  reduced : FreeGroup.IsReduced w
  nonempty : w≠[]
  left : ∀ i d v, w=(i,d)::v → i≠ -1 ∧ i≠0
  right : ∀ i d v, w=v++[(i,d)] → i≠0 ∧ i≠1

theorem Trimmed.reject {w : Walk} (h : Trimmed w) : fits w=false := by
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,fits_iff]
  rintro ⟨u,v,e,a,b⟩
  have hu : u=[] := by
    cases u with
    | nil => rfl
    | cons p l =>
      obtain ⟨i,d⟩ := p
      have := a i d (by simp)
      have := h.left i d (l++v) e
      omega
  rw [hu,List.nil_append] at e
  subst v
  obtain ⟨l,⟨i,d⟩,rfl⟩ : ∃ (l : Walk) (p : ℤ × Bool), w=l++[p] :=
    ⟨_,_,(List.dropLast_append_getLast h.nonempty).symm⟩
  have := h.right i d l rfl
  have := (off_iff _).mp b i d (by simp)
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
