import Proofs.CompassBalanceCosets

/-! An extra zero requires distinct bad positions for the two Laurent directions. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

open Gate

abbrev Records := List (ℤ × ℤ)

inductive Itinerary : ℤ → ℤ → F2 → Records → Prop
  | start (q : ℤ) {k : ℤ} (e : k≠0) :
      Itinerary 1 q (axisGen^q*(generator (-1) k*1)) []
  | more {i r : ℤ} {x : F2} {l : Records} (tail : Itinerary (-i) r x l)
      (q k : ℤ) (n : k≠0) :
      Itinerary i (power i q) (axisGen^q*(generator (-i) k*x)) ((power i k,power i q-r)::l)

def Bad (k l : ℤ) := k < l ∧
  ((0 < k ∧ 2*k ≤ l) ∨ k= -1 ∨ (k≤ -2 ∧ ¬2 ∣ l-k))

theorem not_allowed {k l : ℤ} (n : k≠0) : ¬Allowed k l ↔ Bad k l := by
  unfold Allowed Bad
  omega

variable {i r k : ℤ} {x u v : F2} {l : Records}

theorem Itinerary.scan (a : Itinerary i r x l) (d : Bool)
    (s : ∀ p ∈ l, ¬Bad (orient d p.1) (orient d p.2)) : Passage d i r x := by
  induction a with
  | start q n => exact .start q n
  | @more i r x l _ q k n ih =>
    refine .more (ih (fun p t => s _ (List.mem_cons_of_mem _ t))) q k ?_
    have e : orient d (power i k) ≠ 0 := by unfold orient power; split_ifs <;> omega
    by_contra h
    exact s _ (List.mem_cons_self ..) ((not_allowed e).mp h)

def Extremes (l : Records) :=
  (∃ p ∈ l, Bad p.1 p.2) ∧ (∃ p ∈ l, Bad (-p.1) (-p.2))

theorem Itinerary.extremes (a : Itinerary 1 r x l) (n : k≠0)
    (c : Left u) (b : v ∈ H) (z : Gate.zero (u*(generator 1 k*x)*v)) :
    Extremes l := by
  have f (d : Bool) : ∃ p ∈ l, Bad (orient d p.1) (orient d p.2) := by
    by_contra! h
    exact (a.scan d h).nonzero n (strip_left c (strip_right b z))
  exact ⟨f false,f true⟩

theorem Extremes.plain (t : Extremes l) (h : ∀ p ∈ l, p.2=0) :
    (∃ p ∈ l, p.1 < 0 ∧ ¬2 ∣ p.1) ∧ (∃ p ∈ l, 0 < p.1 ∧ ¬2 ∣ p.1) := by
  obtain ⟨⟨p,hp,u⟩,q,hq,v⟩ := t
  have := h p hp
  have := h q hq
  unfold Bad at u v
  exact ⟨⟨p,hp,by omega⟩,q,hq,by omega⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
