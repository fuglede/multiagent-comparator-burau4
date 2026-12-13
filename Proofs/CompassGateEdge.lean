import Proofs.CompassGateAdjacency

/-! A nonedge orthogonality certificate gives a nonidentity braid in the kernel. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open NormalizedReflectionFrame

def forwardWord (x : F2) := if V (crossGen*x)=1 then x else x⁻¹
def edgeBraid (x : F2) := probe (crossGen*forwardWord x)

theorem edge_witness {x : F2} (h : Orthogonal x) (t : ¬Adjacent x) :
    edgeBraid x ≠ 1 ∧ rho (edgeBraid x) = 1 := by
  rw [edgeBraid,forwardWord]
  split
  next v => exact witness v ((corner_zero _).mpr h) (fun s => t (.inl ((down_iff _).mpr s)))
  next v =>
    exact witness (h.choose.resolve_left v) ((corner_zero _).mpr h.inv)
      (fun s => t (.inr ((down_iff _).mpr s)))

theorem faithful_iff_adjacent :
    Function.Injective rho ↔ ∀ x, Orthogonal x ↔ Adjacent x := by
  constructor
  · intro h x
    refine ⟨fun a => ?_,Adjacent.zero⟩
    by_contra t
    obtain ⟨p,q⟩ := edge_witness a t
    exact p (h (q.trans (map_one rho).symm))
  intro e
  apply faithful_iff_split.mpr
  intro x v
  refine ⟨fun a => ?_,Split.zero⟩
  have t : Faces (crossGen⁻¹*x) := by rw [Faces,mul_inv_cancel_left,v]
  have z : Orthogonal (crossGen⁻¹*x) := (corner_zero _).mp (by rwa [mul_inv_cancel_left])
  have s := (down_iff _).mp (t.adjacent.mp ((e _).mp z))
  rwa [mul_inv_cancel_left] at s

theorem unfaithful_iff_nonedge :
    (∃ b : Braid, b≠1 ∧ rho b=1) ↔ ∃ x, Orthogonal x ∧ ¬Adjacent x := by
  constructor
  · rintro ⟨b,h,e⟩
    by_contra! a
    have f := faithful_iff_adjacent.mpr (fun x => ⟨a x,Adjacent.zero⟩)
    exact h (f (e.trans (map_one rho).symm))
  · rintro ⟨x,h,t⟩
    exact ⟨_,edge_witness h t⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
