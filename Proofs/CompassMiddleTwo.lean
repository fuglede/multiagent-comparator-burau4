import Proofs.CompassMiddleSeeds

/-! The closed fibre of the one-turn scalar has exactly two images. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

open Gate
variable {x : F2}

theorem image_pair (u : closed x) (t : atTurn x) :
    X x=X seed ∨ X x=X otherSeed := by
  obtain ⟨p,q,a⟩ := turn_exists (index_zero.mp u.1) t
  obtain ⟨r,s,b⟩ := turn_exists (index_zero.mp seed_mem.1.1) seed_turn
  rcases a.options with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases b.options with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl (a.read b u seed_mem.1)
  · exact .inr (a.read b.swap u other_closed)
  · exact .inr (a.read b.swap u other_closed)
  exact .inl (a.read b u seed_mem.1)

theorem images_ne : X seed ≠ X otherSeed := by
  intro t
  have v : tailCol seed=tailCol otherSeed := by simp only [tailCol,t]
  obtain ⟨p,q,h⟩ := turn_exists (index_zero.mp seed_mem.1.1) seed_turn
  have a : p=q := mul_left_cancel₀ Resolve.weight_peak.ne
    (by rw [← h.up,← h.swap.up,v])
  have n : longer ≠ T 2 := by
    intro w
    have e : sq longer=sq tri := sq_shift _ _
    rw [w,sq,invert_T,← T_add,add_neg_cancel,T_zero] at e
    have z := tri_energy
    rw [← e,show (1:R).coeff 0=1 by simp] at z
    omega
  rcases h.options with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact n a.symm
  exact n a

theorem image_pair_iff (u : closed x) :
    atTurn x ↔ X x=X seed ∨ X x=X otherSeed := by
  refine ⟨image_pair u,?_⟩
  rintro (t|t)
  · simpa only [atTurn,observable,tailCol,t] using seed_turn
  simpa only [atTurn,observable,tailCol,t] using other_turn

def fibre := {x : F2 | closed x ∧ atTurn x}

theorem fibre_of_faithful (h : Faithful) : fibre={seed,otherSeed} := by
  ext x
  constructor
  · rintro ⟨u,t⟩
    rw [Set.mem_insert_iff,Set.mem_singleton_iff]
    exact (image_pair u t).imp (fun e => faithful_iff_free.mp h (rho_eq.mp e))
      (fun e => faithful_iff_free.mp h (rho_eq.mp e))
  rw [Set.mem_insert_iff,Set.mem_singleton_iff]
  rintro (rfl|rfl)
  · exact ⟨seed_mem.1,seed_turn⟩
  exact ⟨other_closed,other_turn⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
