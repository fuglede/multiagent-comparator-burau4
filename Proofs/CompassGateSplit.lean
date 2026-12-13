import Proofs.CompassGateProbe

/-! The exceptional products form the product of two adjacent vertex groups. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def Left (x : F2) := crossGen⁻¹*x*crossGen ∈ H
def Split (x : F2) := ∃ f g, Left f ∧ g ∈ H ∧ x=f*g

theorem left_iff (x : F2) : Left x ↔ other x=x := by
  rw [Left,← fixed_iff,map_mul,map_mul,map_inv,shear_b,zpow_neg_one]
  rw [show (axisGen⁻¹*crossGen)⁻¹*shear 1 x*(axisGen⁻¹*crossGen) =
      crossGen⁻¹*other x*crossGen by rw [other]; group]
  rw [mul_left_inj,mul_right_inj]

theorem other_mul (x y : F2) : other (x*y) = other x * other y := by
  simp only [other,map_mul]
  group

theorem Split.one {x : F2} (s : Split x) : probe x=1 := by
  obtain ⟨f,g,a,b,rfl⟩ := s
  rw [probe_one,defect,other_mul,(left_iff _).mp a,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  have u : axisGen ∈ H := color_mem false
  rw [other,(fixed_iff _).mpr b]
  exact H.mul_mem (H.inv_mem b) (H.mul_mem (H.mul_mem u b) (H.inv_mem u))

theorem split_of_one {x u : F2} (a : Keeps x u) (h : probe x=1) :
    Left (x*u⁻¹) := by
  have b : Keeps axisGen axisGen := Keeps.vertex (color_mem false)
  have e : defect x = u⁻¹ * (axisGen*u*axisGen⁻¹) :=
    (Keeps.vertex ((probe_one _).mp h)).unique (a.inv.mul ((b.mul a.shear).mul b.inv))
  rw [defect,inv_mul_eq_iff_eq_mul] at e
  rw [left_iff,other_mul,e,other,(fixed_iff _).mpr (H.inv_mem a.mem)]
  group

theorem probe_iff {x : F2} (v : V x=1) : probe x=1 ↔ Split x := by
  obtain ⟨u,t⟩ := keeps_some v
  exact ⟨fun h => ⟨_,_,split_of_one t h,t.mem,(inv_mul_cancel_right _ _).symm⟩,Split.one⟩


theorem Left.zero {x : F2} (h : Left x) : X x 1 0=0 := by
  let f := crossGen⁻¹*x*crossGen
  have v := vertex_of_mem (show f∈H from h)
  rw [show x = crossGen*f*crossGen⁻¹ by unfold f; group,X_mul,X_mul,cross_X.1,cross_X.2]
  simp [Matrix.mul_apply,Fin.sum_univ_three,exch,refl,Matrix.vecMul,dotProduct,v.top.1,v.top.2]

theorem Split.zero {x : F2} (s : Split x) : X x 1 0=0 := by
  obtain ⟨f,g,a,b,rfl⟩ := s
  obtain ⟨u,v⟩ := (vertex_of_mem b).side
  simp [X_mul,Matrix.mul_apply,Fin.sum_univ_three,u,v,a.zero]

theorem witness {x : F2} (v : V x=1) (h : X x 1 0=0) (e : ¬ Split x) :
    probe x≠1 ∧ rho (probe x)=1 :=
  ⟨fun t => e ((probe_iff v).mp t),probe_kernel h⟩
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
