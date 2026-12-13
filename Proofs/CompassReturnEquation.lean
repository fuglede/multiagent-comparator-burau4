import Proofs.CompassReturnParity

/-! The coefficient difference is an integral multiple of the leader, with a bound in terms of depth. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch
noncomputable section

variable {d a m t n f : ℤ} {l : List Bool} {s i : Bool}

def adjustment (l : List Bool) (f : ℤ) := if l.head?=some false then f else 0

theorem Route.adjusted (g : Route a m d t n f l s) :
    twist l t= -a ∧ edge a m (d-cost l) (twist l (n+adjustment l f)+blocks true l*twist l t) s := by
  cases g with
  | two l =>
    simp only [twist,cost,blocks,adjustment,List.head?_nil,reduceCtorEq,↓reduceIte,
      zero_mul,add_zero,sub_zero]
    exact ⟨True.intro,.inl ⟨rfl,l⟩⟩
  | three l =>
    simp only [twist,cost,blocks,adjustment,List.head?_nil,reduceCtorEq,↓reduceIte,
      zero_mul,add_zero,sub_zero]
    exact ⟨True.intro,.inr ⟨rfl,rfl,l⟩⟩
  | @same d t n f v s g =>
    obtain ⟨e,u⟩ := g.count (i:=false) rfl
    simp only [cost,blocks,twist,adjustment,List.head?_cons,↓reduceIte,
      show d-(2+cost v)=d-2-cost v by omega]
    refine ⟨e,?_⟩
    simp only [twist_add] at u ⊢
    convert u using 1
    ring
  | @turn d t n f v s g =>
    simp only [twist,cost,blocks,adjustment,List.head?_cons,Option.some.injEq,Bool.true_eq_false,
      ↓reduceIte,add_zero,show d-(3+cost v)=d-3-cost v by omega]
    exact g.count (i:=true) rfl

def residue (c : ℤ) (s : Bool) (r : ℤ) :=
  (c=2 ∧ (r=1 ∨ (s=true ∧ r=0) ∨ (s=false ∧ r=2))) ∨
  (c=3 ∧ s=true ∧ (r=1 ∨ r=2))

theorem Route.equation (g : Route a m d t n f l s) :
    twist l t= -a ∧ ∃ r : ℤ, residue (d-cost l) s r ∧
      m+twist l (n+adjustment l f)=(blocks true l+r)*a := by
  obtain ⟨e,u⟩ := g.adjusted
  rw [e] at u
  refine ⟨e,?_⟩
  rcases u with ⟨z,h|⟨b,h⟩|⟨b,h⟩⟩ | ⟨z,b,h|h⟩
  · exact ⟨1,.inl ⟨z,.inl rfl⟩,by linear_combination h⟩
  · exact ⟨0,.inl ⟨z,.inr (.inl ⟨b,rfl⟩)⟩,by linear_combination h⟩
  · exact ⟨2,.inl ⟨z,.inr (.inr ⟨b,rfl⟩)⟩,by linear_combination h⟩
  · exact ⟨1,.inr ⟨z,b,.inl rfl⟩,by linear_combination h⟩
  exact ⟨2,.inr ⟨z,b,.inr rfl⟩,by linear_combination h⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
