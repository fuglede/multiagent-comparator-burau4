import Proofs.CompassFlankAnchor

/-! The one-equation criterion with the integer and sixth-root filters on a negative suffix. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

structure Boundary (w : Walk) : Prop where
  levels : Negative w
  reduced : FreeGroup.IsReduced (anchored w)
  filtered : Pole.Filtered (anchored w)
  short : 3 ≤ w.length
  first : (accumulate w).p = -2
  second : |(Pole.collectData w).c| = 2
  phase : Pole.charge (w.map fun p => (p.1,sign p.2)) % 6 = 1

theorem boundary {w : Walk} (h : Negative w) (a : FreeGroup.IsReduced (anchored w))
    (e : equation w) : Boundary w := by
  have t : accepts (vec (Y (anchored w))) := by
    apply (accepts_iff _).mpr
    apply Reach.start
    exact (equation_iff _).mp e
  have g := Pole.filtered (h.outer a) t
  refine ⟨h,a,g,?_,?_,?_,?_⟩
  · have := g.long
    simpa [anchored] using this
  · have := g.arithmetic.1
    change 1*((-1:ℤ)*(-1-1))+(accumulate w).p=0 at this
    omega
  · have b := g.jet.1
    change 2*(Pole.collectData w).e+(Pole.collectData w).c=0 at b
    rw [abs_eq_max_neg]
    have := Pole.data_sign w
    omega
  · have f := g.residue
    rw [anchored,List.map_cons,Pole.charge,List.map_cons,List.sum_cons] at f
    change (-1+Pole.charge (w.map fun p => (p.1,sign p.2)))%6=0 at f
    omega

theorem Boundary.reject {w : Walk} (b : Boundary w) : ¬scan w := by
  intro t
  have := (arithmetic_test ((scan_iff _).mp t)).1
  have := b.first
  omega

theorem faithful_iff_boundary :
    Function.Injective rho ↔ ∀ w : Walk, Boundary w → ¬equation w := by
  rw [faithful_iff_negative]
  exact ⟨fun f w b => f w b.levels b.reduced,fun f w h a e => f w (boundary h a e) e⟩

theorem unfaithful_iff_boundary :
    (∃ b : Braid, b≠1 ∧ rho b=1) ↔ ∃ w : Walk, Boundary w ∧ equation w := by
  rw [unfaithful_iff_negative]
  exact ⟨fun ⟨w,h,a,e⟩ => ⟨w,boundary h a e,e⟩,
    fun ⟨w,b,e⟩ => ⟨w,b.levels,b.reduced,e⟩⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
