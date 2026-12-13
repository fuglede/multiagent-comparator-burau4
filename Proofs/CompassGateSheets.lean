import Proofs.CompassGateBridge

/-! Read a transverse block on either side of the common axis. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

variable {x : F2}

theorem right_sheet (h : x ∈ H) (t : ¬ Left x) :
    Sheet (X x 1 1) (X x 1 2) (X x 2 1) (X x 2 2) :=
  (stage_vertex h).sheet (.inl (fun u => t (right_axis h u)))
    (congrArg (fun A : Mat => A 2 2) (vertex_of_mem h).base)

theorem Left.base (h : Left x) : V x=1 := by
  have t := (vertex_of_mem (show crossGen⁻¹*x*crossGen∈H from h)).base
  rw [show x=crossGen*(crossGen⁻¹*x*crossGen)*crossGen⁻¹ by group,
    V_mul,V_mul,t,mul_one,← V_mul,mul_inv_cancel,V_one]

theorem Left.sheet (h : Left x) (t : x ∉ H) :
    Sheet (X x 0 0) (X x 0 2) (X x 2 0) (X x 2 2) := by
  have u : X x 2 0≠0 := fun u => t (h.axis u)
  have e : mom 0 (X x 2 2) = 1 := congrArg (fun A : Mat => A 2 2) h.base
  have f (i j : Fin 3) : (exch * X x * exch) i j =
      X x (if i=1 then 0 else if i=0 then 1 else 2) (if j=1 then 0 else if j=0 then 1 else 2) := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMul,dotProduct,exch]
  simpa [f] using
    (stage_left h).sheet (.inr (by simpa [f] using u)) (by simpa [f] using e)

theorem Left.line (h : Left x) : ∃ k : ℤ, X x 1 1 = T k := by
  obtain ⟨i,u⟩ := scalar (vertex_of_mem (show crossGen⁻¹*x*crossGen∈H from h))
  refine ⟨-i,?_⟩
  rw [X_mul,X_mul,cross_X.1,cross_X.2] at u
  simpa [Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMul,dotProduct,exch,refl] using u

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
