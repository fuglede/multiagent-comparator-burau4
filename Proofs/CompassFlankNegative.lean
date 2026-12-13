import Proofs.CompassFlankMinimum

/-! A counterexample can be taken to start with a fixed positive letter and use only negative levels. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def translate (s : ℤ) (w : Walk) : Walk := w.map fun p => (p.1+s,p.2)

theorem translated (s : ℤ) (w : Walk) :
    Y (translate s w) = (crossGen^s)⁻¹*Y w*crossGen^s := by
  induction w with
  | nil => simp [translate,show Y []=1 from map_one exchange]
  | cons p l ih =>
    obtain ⟨i,d⟩ := p
    rw [show translate s ((i,d)::l)=(i+s,d)::translate s l from rfl,Y_cons,Y_cons,ih]
    simp only [generator,neg_add_rev,zpow_add,zpow_neg]
    group

def Negative (w : Walk) := ∀ p ∈ w, p.1<0

theorem shift_negative {w : Walk} (h : Minimum w) :
    ∃ v, Minimum v ∧ Negative v ∧ ∃ d, (-1,d) ∈ v := by
  have hn : w≠[] := by
    rintro rfl
    exact h.kernel.1 (map_one exchange)
  have ht : w.toFinset.Nonempty := by
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ hn
    exact ⟨p,List.mem_toFinset.mpr hp⟩
  obtain ⟨⟨j,d⟩,e,t⟩ := Finset.exists_max_image w.toFinset Prod.fst ht
  let s := -1-j
  refine ⟨translate s w,h.conjugate _ (translated s w) (by simp [translate]),?_,d,?_⟩
  · intro p hp
    obtain ⟨⟨i,b⟩,hi,rfl⟩ := List.mem_map.mp hp
    have g : i≤j := t _ (List.mem_toFinset.mpr hi)
    change i+s < 0
    omega
  · exact List.mem_map.mpr ⟨(j,d),List.mem_toFinset.mp e,Prod.ext (by change j+s= -1; omega) rfl⟩

theorem reverse_mem {w : Walk} {i : ℤ} {d : Bool} :
    (i,d) ∈ reverseSigns w ↔ (i,!d) ∈ w := by
  induction w with
  | nil => simp [reverseSigns]
  | cons p l ih =>
    obtain ⟨j,b⟩ := p
    simp [reverseSigns,ih,or_comm]

theorem negative_minimum (h : ∃ b : Braid, b≠1 ∧ rho b=1) :
    ∃ w, Negative w ∧ Minimum ((-1,false)::w) := by
  obtain ⟨w,hw⟩ := exists_minimum h
  obtain ⟨v,hv,a,d,b⟩ := shift_negative hw
  have g : ∃ t, Minimum t ∧ Negative t ∧ (-1,false) ∈ t := by
    cases d
    · exact ⟨v,hv,a,b⟩
    · refine ⟨_,hv.reverse,?_,reverse_mem.mpr b⟩
      rintro ⟨i,d⟩ u
      exact a (i,!d) (reverse_mem.mp u)
  obtain ⟨t,ht,u,e⟩ := g
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp e
  refine ⟨r++l,?_,ht.rotate⟩
  intro p hp
  exact u _ (by simp at hp ⊢; tauto)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
