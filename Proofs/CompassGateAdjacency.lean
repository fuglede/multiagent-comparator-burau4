import Proofs.CompassGateOrthogonal

/-! Distinguish adjacency in the free group from adjacency of its matrix images. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def Down (x : F2) := ∃ u ∈ H, ∃ v ∈ H, x=u*crossGen⁻¹*v
def Adjacent (x : F2) := Down x ∨ Down x⁻¹

variable {x : F2}

theorem down_iff (x : F2) : Down x ↔ Split (crossGen*x) := by
  constructor
  · rintro ⟨u,a,v,b,rfl⟩
    refine ⟨crossGen*u*crossGen⁻¹,v,?_,b,by group⟩
    simpa [Left,mul_assoc] using a
  rintro ⟨f,g,a,b,t⟩
  refine ⟨_,a,g,b,?_⟩
  rw [← inv_mul_cancel_left crossGen x,t]
  group

theorem Down.faces (a : Down x) : Faces x := by
  obtain ⟨u,h,v,t,rfl⟩ := a
  rw [faces_iff,V_mul,V_mul,(vertex_of_mem h).base,(vertex_of_mem t).base,one_mul,mul_one]

theorem Faces.unique (a : Faces x) : ¬ Faces x⁻¹ := by
  intro b
  have e := V_mul (crossGen*x⁻¹) x
  rw [inv_mul_cancel_right,b,one_mul,(faces_iff _).mp a] at e
  have u := congrArg (fun M : Mat => M 2 0) e
  rw [cross_V.1,cross_V.2] at u
  revert u; decide

theorem Faces.adjacent (a : Faces x) : Adjacent x ↔ Down x :=
  ⟨fun h => h.resolve_right (fun b => a.unique b.faces),Or.inl⟩

theorem Down.zero (a : Down x) : Orthogonal x :=
  (corner_zero x).mp ((down_iff x).mp a).zero

theorem Adjacent.zero (a : Adjacent x) : Orthogonal x := by
  rcases a with t|t
  · exact t.zero
  simpa only [inv_inv] using t.zero.inv

theorem adjacent_iff (x : F2) : Adjacent x ↔
    ∃ u ∈ H, ∃ v ∈ H, ∃ i : ℤ, (i=1 ∨ i= -1) ∧ x=u*crossGen^i*v := by
  constructor
  · rintro (⟨u,a,v,b,t⟩|⟨u,a,v,b,t⟩)
    · exact ⟨u,a,v,b,-1,.inr rfl,by rw [t,zpow_neg_one]⟩
    refine ⟨_,H.inv_mem b,_,H.inv_mem a,1,.inl rfl,?_⟩
    rw [← inv_inv x,t,zpow_one]; group
  rintro ⟨u,a,v,b,i,rfl|rfl,rfl⟩
  · right
    exact ⟨_,H.inv_mem b,_,H.inv_mem a,by rw [zpow_one]; group⟩
  exact .inl ⟨u,a,v,b,by rw [zpow_neg_one]⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
