import Proofs.CompassMiddleTwo

/-! A third closed word with this prescribed Laurent polynomial gives a nonidentity kernel braid. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {x : F2}

def extra (x : F2) := x∈fibre ∧ x≠seed ∧ x≠otherSeed

theorem witness (h : extra x) : ∃ y ∈ ({seed,otherSeed} : Set F2),
    foldFree (x*y⁻¹)≠1 ∧ rho (foldFree (x*y⁻¹))=1 := by
  have t (y : F2) (e : X x=X y) (n : x≠y) :
      foldFree (x*y⁻¹)≠1 ∧ rho (foldFree (x*y⁻¹))=1 := by
    constructor
    · intro a
      exact n (mul_inv_eq_one.mp (foldFree_injective (a.trans (map_one foldFree).symm)))
    rw [map_mul,map_inv,map_mul,map_inv,rho_eq.mp e,mul_inv_cancel]
  rcases image_pair h.1.1 h.1.2 with a|a
  · exact ⟨seed,by simp,t seed a h.2.1⟩
  exact ⟨otherSeed,by simp,t otherSeed a h.2.2⟩

theorem in_fibre (h : rho (foldFree x)=1) (n : ℕ) : x^n*seed∈fibre := by
  have t : X (x^n*seed)=X seed := by
    rw [rho_eq,map_mul,map_pow,map_mul,map_pow,h,one_pow,one_mul]
  have z := (translate_seed h n).1
  exact ⟨z,(image_pair_iff z).mpr (.inl t)⟩

theorem faithful_iff_fibre : Faithful ↔ fibre.Finite :=
  ⟨fun h => by rw [fibre_of_faithful h]; simp,fun t => faithful_of_finite t in_fibre⟩

theorem two_or_infinite : (fibre={seed,otherSeed} ∧ fibre.ncard=2) ∨ fibre.Infinite := by
  by_cases h : Faithful
  · left
    rw [fibre_of_faithful h]
    exact ⟨rfl,Set.ncard_pair (fun e => images_ne (congrArg X e))⟩
  exact .inr (mt faithful_iff_fibre.mpr h)

theorem faithful_iff_pair : Function.Injective rho ↔ fibre={seed,otherSeed} := by
  refine ⟨fibre_of_faithful,fun t => faithful_iff_fibre.mpr ?_⟩
  rw [t]; simp

theorem unfaithful_iff_extra :
    (∃ b : Braid, b≠1 ∧ rho b=1) ↔ ∃ x : F2, extra x := by
  constructor
  · rintro ⟨b,n,t⟩
    by_contra! h
    have a : fibre ⊆ {seed,otherSeed} := by
      intro x u
      rw [Set.mem_insert_iff,Set.mem_singleton_iff]
      by_contra! e
      exact h x ⟨u,e⟩
    have hf := faithful_iff_fibre.mpr (((Set.finite_singleton otherSeed).insert seed).subset a)
    exact n (hf (t.trans (map_one rho).symm))
  rintro ⟨x,h⟩
  obtain ⟨y,_,u⟩ := witness h
  exact ⟨_,u⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
