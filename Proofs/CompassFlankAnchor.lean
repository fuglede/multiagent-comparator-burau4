import Proofs.CompassFlankNegative

/-! A single fixed Laurent equation on words using only negative levels. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def anchored (w : Walk) : Walk := (-1,false)::w

def equation (w : Walk) :=
  T (-1)*X (Y w) 1 0 + (jump 1*X (Y w) 0 0 + bottom 1*X (Y w) 2 0) = 0

theorem equation_iff (w : Walk) : equation w ↔ hit (Y (anchored w)) := by
  obtain ⟨_,u,v,t,a,b,c⟩ := W_entries 1
  rw [anchored,Y_cons,hit,cut,X_mul]
  change equation w ↔ (W 1*X (Y w)) 1 0 + (W 1*X (Y w)) 2 0 = 0
  simp [equation,Matrix.mul_apply,Fin.sum_univ_three,u,v,t,a,b,c]

theorem Negative.out_eq {w : Walk} (h : Negative w) : out w=w := by
  induction w with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨i,d⟩ := p
    have e : i<0 := h (i,d) (by simp)
    rw [out,ite_eq_right (by omega),ih (fun q g => h q (List.mem_cons_of_mem _ g))]

theorem Negative.outer {w : Walk} (h : Negative w) (a : FreeGroup.IsReduced (anchored w)) :
    Outer (anchored w) := by
  have t : Negative (anchored w) := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl|e
    · decide
    · exact h _ e
  refine ⟨a,by rw [t.out_eq]; simp [anchored],?_,?_⟩
  · intro i d v e
    have : i<0 := t (i,d) (by rw [e]; simp)
    omega
  · intro i d v e
    have : i<0 := t (i,d) (by rw [e]; simp)
    omega

theorem anchor_hit {w : Walk} (h : Minimum (anchored w)) : equation w := by
  rw [equation_iff,hit,cut,h.kernel.2]
  simp

theorem anchor_witness {w : Walk} (h : Negative w) (a : FreeGroup.IsReduced (anchored w))
    (e : equation w) :
    candidate (Y (anchored w))≠1 ∧ rho (candidate (Y (anchored w)))=1 := by
  exact certificate ((equation_iff _).mp e)
    (fun t => (h.outer a).off ((mem_iff a).mp t))

theorem unfaithful_iff_negative :
    (∃ b : Braid, b≠1 ∧ rho b=1) ↔
      ∃ w : Walk, Negative w ∧ FreeGroup.IsReduced (anchored w) ∧ equation w := by
  constructor
  · intro h
    obtain ⟨w,e,t⟩ := negative_minimum h
    exact ⟨w,e,t.reduced,anchor_hit t⟩
  · rintro ⟨w,h,a,e⟩
    exact ⟨_,anchor_witness h a e⟩

theorem faithful_iff_negative :
    Function.Injective rho ↔
      ∀ w : Walk, Negative w → FreeGroup.IsReduced (anchored w) → ¬ equation w := by
  constructor
  · intro f w h a e
    obtain ⟨g,b⟩ := anchor_witness h a e
    exact g (f (b.trans (map_one rho).symm))
  · intro h
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro x hx
    by_contra hn
    obtain ⟨w,e,a,t⟩ := unfaithful_iff_negative.mp ⟨x,hn,hx⟩
    exact h w e a t

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
