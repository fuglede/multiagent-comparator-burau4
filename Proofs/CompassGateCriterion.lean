import Proofs.CompassGateNegative

/-! Faithfulness as the absence of an unexpected zero in position 10. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open Flank

def zero (x : F2) := X x 1 0 = 0

def Deep (w : Walk) := Negative w ∧ FreeGroup.IsReduced w ∧ ∃ i d, (i,d) ∈ w ∧ i < -1

theorem Deep.witness {w : Walk} (h : Deep w) (a : zero (Y w)) :
    probe (Y w) ≠ 1 ∧ rho (probe (Y w))=1 := by
  obtain ⟨n,r,i,d,t,e⟩ := h
  refine ⟨fun b => ?_,probe_kernel a⟩
  have := (negative_probe n r).mp b i d t
  omega

theorem normalized (h : ∃ b : Braid, b≠1 ∧ rho b=1) :
    ∃ w, Boundary w ∧ Deep (Flank.translate (-1) (Flank.anchored w)) ∧
      zero (Y (Flank.translate (-1) (Flank.anchored w))) := by
  obtain ⟨w,n,a⟩ := negative_minimum h
  have e : Negative (Flank.anchored w) := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl|u
    · decide
    exact n p u
  have t := a.conjugate _ (Flank.translated (-1) (Flank.anchored w))
    (by simp [Flank.translate,Flank.anchored])
  refine ⟨w,boundary n a.reduced (anchor_hit a),⟨?_,t.reduced,-2,false,?_,by decide⟩,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have := e q hq
    change q.1 + -1 < 0
    omega
  · exact List.mem_map.mpr ⟨(-1,false),by simp [Flank.anchored],rfl⟩
  · simp [zero,t.kernel.2]

theorem faithful_iff_zero :
    Function.Injective rho ↔ ∀ w, Deep w → ¬zero (Y w) := by
  constructor
  · intro h w d t
    obtain ⟨a,b⟩ := d.witness t
    exact a (h (b.trans (map_one rho).symm))
  intro e
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro b hb
  by_contra hn
  obtain ⟨_,_,a,t⟩ := normalized ⟨b,hn,hb⟩
  exact e _ a t

theorem faithful_iff_split :
    Function.Injective rho ↔ ∀ x, V x=1 → (zero x ↔ Split x) := by
  constructor
  · intro h x v
    exact ⟨fun e => (probe_iff v).mp (h ((probe_kernel e).trans (map_one rho).symm)),Split.zero⟩
  intro h
  rw [faithful_iff_zero]
  intro w a e
  exact (a.witness e).1 ((h _ (word_base w)).mp e).one

theorem unfaithful_iff_zero :
    (∃ b : Braid, b≠1 ∧ rho b=1) ↔ ∃ w, Deep w ∧ zero (Y w) := by
  constructor
  · intro h
    obtain ⟨w,_,a,t⟩ := normalized h
    exact ⟨_,a,t⟩
  · rintro ⟨w,a,t⟩
    exact ⟨_,a.witness t⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
