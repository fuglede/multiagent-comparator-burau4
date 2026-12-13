import Proofs.CompassVertexCyclic

/-! Exact intersections of the vertex image with conjugates that move its line. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame

def Meets (x : F2) := ∃ f g, Pair x f g ∧ f ≠ 1

variable {x : F2}

theorem kinds (hm : Moves x) (h : Meets x) : Edge x ∨ Rim x := by
  obtain ⟨f,g,p,hn⟩ := h
  rcases alternatives p.left p.right hn hm p.eq with
    ⟨k,d,e,hk,⟨u,hu,rfl⟩,⟨v,hv,rfl⟩⟩ | ⟨n,hnz,⟨u,hu,rfl⟩,⟨v,hv,rfl⟩⟩
  · have hh := peel p.eq
    rw [zpow_neg,← inv_zpow] at hh
    obtain ⟨a,ha,b,hb,i,hi,he⟩ := pure_edge (remove_power hk hh)
    refine .inl ⟨u*a,H.mul_mem hu ha,b*v⁻¹,H.mul_mem hb (H.inv_mem hv),i,hi,?_⟩
    have e := congrArg (fun y => X u * y * X v⁻¹) he
    simpa only [← X_mul,mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel_left] using e
  · exact .inr ⟨u,hu,v,hv,remove_power hnz (peel p.eq)⟩

theorem intersection (hm : Moves x) : Meets x ↔ Edge x ∨ Rim x := by
  refine ⟨kinds hm,?_⟩
  rintro (h|h)
  · obtain ⟨f,g,_,p,_⟩ := h.generates hm
    exact ⟨f,g,p.toPair,p.nontrivial⟩
  · obtain ⟨f,g,p,_⟩ := h.generates hm
    exact ⟨f,g,p.toPair,p.nontrivial⟩

theorem exclusive (h : Rim x) : ¬ Edge x := fun e => nonzero_of_base h.base e.zero

theorem cyclic (hm : Moves x) (h : Meets x) : ∃ f g, Generates x f g := by
  rcases kinds hm h with e|r
  · obtain ⟨f,g,_,p,_⟩ := e.generates hm
    exact ⟨f,g,p⟩
  · obtain ⟨f,g,p,_⟩ := r.generates hm
    exact ⟨f,g,p⟩

theorem zero_height (hm : Moves x) (hv : V x = 1) :
    Meets x ↔ Rim x :=
  ⟨fun h => (kinds hm h).resolve_left (fun e => nonzero_of_base hv e.zero),
   fun r => (intersection hm).mpr (.inr r)⟩

theorem other_height (hm : Moves x) (hv : V x ≠ 1) :
    Meets x ↔ Edge x :=
  ⟨fun h => (kinds hm h).resolve_right (fun r => hv r.base),
   fun e => (intersection hm).mpr (.inl e)⟩

end
end Burau4.Compass.Signal.Band.Spectrum
