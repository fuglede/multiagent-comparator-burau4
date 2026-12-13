import Proofs.CompassPoleExterior

/-! The strengthened reduction keeps the same bounded scan and the same explicit witness. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

structure Filtered (w : Walk) : Prop extends Remaining w where
  long : 4 ≤ w.length
  jet : viable (collectData w)
  residue : charge (w.map fun p => (p.1,sign p.2)) % 6 = 0
  sixth : Z (Y w) (angle w) 0 0 = 1
  holes : ∀ (v t : Walk) (i k : ℤ), i≠0 → i≠1 → k≠0 →
    Y w = Y v*generator i k*Y t → (i,k) ∈ insertions v t
  front : ∀ (v : Walk) (u : F2) (i k : ℤ), i≠0 → i≠1 → k≠0 → u ∈ H →
    Y w = generator i k*u*Y v → (i,k) ∈ heads v
  balance : ∀ (l : Powers) (k : ℤ), Spells l (Y w) → Allows k l → Splits (weights k l) 0
  pairs : ∀ i j k l : ℤ, i≠0 → i≠1 → k≠0 → Y w ≠ generator i k*generator j l
  triples : ∀ i j r k l m : ℤ, i≠0 → i≠1 → r≠0 → r≠1 → k≠0 → Signed k l → Signed k m →
    Y w ≠ triple i k j l r m
  middle : ∀ (u : F2) (i j k l : ℤ), 2 ≤ i%6 → k%6≠0 → u ∈ H →
    Y w = generator i k*u*generator j l →
    j=i ∧ l= -k ∧ ∃ m : ℤ, Index u m ∧ m%2=0 ∧ Z u m = 1

theorem filtered {w : Walk} (h : Outer w) (a : accepts (vec (Y w))) : Filtered w := by
  refine ⟨remaining h a,length_four h a,word_test a,charge_walk w a,normalized_test a,
    ?_,?_,fun _ _ t e => (partition t e a).2,no_pair h a,?_,?_⟩
  · intro v t i k hi ho hk e
    rw [e] at a
    exact insertion_mem hi ho hk a
  · intro v u i k hi ho hk hu e
    rw [e] at a
    exact head_mem hi ho hk hu a
  · intro i j r k l m hi ho hr hp hk hl hm e
    rw [e] at a
    exact all_three hi ho hr hp hk hl hm a
  · intro u i j k l hi hk hu e
    rw [e] at a
    exact exterior_pair hi hk hu a

theorem faithful_iff_filtered :
    Function.Injective rho ↔ ∀ w : Walk, Filtered w → ¬ scan w := by
  rw [faithful_iff_outer]
  exact ⟨fun h w e a => h w e.toOuter ((scan_iff _).mp a),
    fun h w e a => h w (filtered e a) ((scan_iff _).mpr a)⟩

theorem unfaithful_iff_filtered :
    (∃ b : Braid, b ≠ 1 ∧ rho b = 1) ↔ ∃ w : Walk, Filtered w ∧ scan w := by
  constructor
  · intro h
    obtain ⟨w,e,a⟩ := unfaithful_iff_outer.mp h
    exact ⟨w,filtered e a,(scan_iff _).mpr a⟩
  · rintro ⟨w,h,a⟩
    exact ⟨_,counterexample h.toRemaining a⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
