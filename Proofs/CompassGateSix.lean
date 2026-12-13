import Proofs.CompassGateSheets

/-! Orthogonality on six alternating vertex blocks forces a split in the free group. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

variable {x y u v s t : F2}

theorem internal (a : x ∈ H) (b : Left y) (c : s ∈ H) (d : Left t)
    (e : zero (x*(y*(s*t)))) :
    Left x ∨ y ∈ H ∨ Left s ∨ t ∈ H := by
  by_contra! h
  obtain ⟨i,f⟩ := b.line
  obtain ⟨j,g⟩ := scalar (vertex_of_mem c)
  apply bridge (right_sheet a h.1) (b.sheet h.2.1) (right_sheet c h.2.2.1)
    (d.sheet h.2.2.2) i (-j)
  have w := (vertex_of_mem c)
  obtain ⟨p,q,r⟩ := b.entries
  simp only [zero,X_mul,Matrix.mul_apply,Fin.sum_univ_three,(vertex_of_mem a).side.1,
    b.zero,d.zero,w.side.1,w.side.2,w.top.2,p,q,r,f,g,
    zero_mul,mul_zero,add_zero,zero_add] at e
  linear_combination e

theorem six (l : Left u) (a : x ∈ H) (b : Left y) (c : s ∈ H) (d : Left t) (r : v ∈ H) :
    zero (u*(x*(y*(s*t)))*v) ↔ Split (u*(x*(y*(s*t)))*v) := by
  refine ⟨fun e => ?_,Split.zero⟩
  rcases internal a b c d (strip_left l (strip_right r e)) with h|h|h|h
  · have z := four ((l.mul h).mul b) c d r
    simp only [mul_assoc] at e z ⊢
    exact z.mp e
  · have z := four l (H.mul_mem a (H.mul_mem h c)) d r
    simp only [mul_assoc] at e z ⊢
    exact z.mp e
  · have z := four l a (b.mul (h.mul d)) r
    simp only [mul_assoc] at e z ⊢
    exact z.mp e
  · have z := four l a b (H.mul_mem c (H.mul_mem h r))
    simp only [mul_assoc] at e z ⊢
    exact z.mp e

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
