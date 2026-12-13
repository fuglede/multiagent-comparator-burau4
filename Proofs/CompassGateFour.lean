import Proofs.CompassGateTriangle

/-! The order criterion is exact on a product of four alternating vertex factors. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


variable {x y u v : F2}

theorem Left.mul (a : Left x) (b : Left y) : Left (x*y) := by
  rw [left_iff,other_mul,(left_iff _).mp a,(left_iff _).mp b]

theorem middle (a : x ∈ H) (b : Left y) (t : zero (x*y)) :
    Left x ∨ y ∈ H := by
  have e := (vertex_of_mem a).side.1
  have h : X x 1 2 * X y 2 0 = 0 := by
    simpa [zero,X_mul,Matrix.mul_apply,Fin.sum_univ_three,e,b.zero] using t
  exact (mul_eq_zero.mp h).imp (right_axis a) b.axis

theorem four (c : Left u) (a : x ∈ H) (b : Left y) (d : v ∈ H) :
    zero (u*(x*y)*v) ↔ Split (u*(x*y)*v) := by
  refine ⟨fun t => ?_,Split.zero⟩
  rcases middle a b (strip_left c (strip_right d t)) with h|h
  · exact ⟨_,_,c.mul (h.mul b),d,rfl⟩
  exact ⟨_,_,c,H.mul_mem (H.mul_mem a h) d,mul_assoc _ _ _⟩

def Four (w : Walk) := ∃ i j k l : Walk,
  w=i++(j++k)++l ∧ Low i ∧ out j=[] ∧ Low k ∧ out l=[]

theorem Four.exact {w : Walk} (f : Four w) (r : FreeGroup.IsReduced w) :
    zero (Y w) ↔ fits w=true := by
  rw [fits_iff,ordered_iff r]
  obtain ⟨i,j,k,l,rfl,a,b,c,d⟩ := f
  have hi : FreeGroup.IsReduced i := r.infix ⟨[],(j++k)++l,by simp [List.append_assoc]⟩
  have hk : FreeGroup.IsReduced k := r.infix ⟨i++j,l,by simp [List.append_assoc]⟩
  rw [Y_append,Y_append,Y_append]
  exact four ((left_levels hi).mpr a) ⟨j,b,rfl⟩ ((left_levels hk).mpr c) ⟨l,d,rfl⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
