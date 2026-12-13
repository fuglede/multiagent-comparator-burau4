import Proofs.CompassGateReduction

/-! Decide the product of adjacent vertex groups by a single cut of a reduced level word. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def Low (v : Walk) := ∀ i d, (i,d) ∈ v → i= -1 ∨ i=0

def Ordered (w : Walk) := ∃ u v : Walk, w=u++v ∧ Low u ∧ out v=[]

theorem Ordered.sub {v w : Walk} (h : Ordered w) (t : v.Sublist w) : Ordered v := by
  obtain ⟨l,r,rfl,a,b⟩ := h
  obtain ⟨i,j,e,u,y⟩ := List.sublist_append_iff.mp t
  exact ⟨_,_,e,fun k d m => a _ _ (u.subset m),
    (off_iff _).mpr (fun k d m => (off_iff _).mp b _ _ (y.subset m))⟩

theorem Left.word {x : F2} (h : Left x) : ∃ w, Low w ∧ x=Y w := by
  obtain ⟨v,a,t⟩ := h
  refine ⟨Flank.translate (-1) v,?_,?_⟩
  · intro i d m
    obtain ⟨⟨j,b⟩,hm,e⟩ := List.mem_map.mp m
    have g : j + -1 = i := (Prod.mk.inj e).1
    have := (off_iff _).mp a _ _ hm
    omega
  rw [Flank.translated,← t,zpow_neg_one]
  group

theorem ordered_iff {w : Walk} (h : FreeGroup.IsReduced w) :
    Ordered w ↔ Split (Y w) := by
  constructor
  · rintro ⟨u,v,rfl,a,b⟩
    exact ⟨_,_,(left_levels (h.infix ⟨[],v,rfl⟩)).mpr a,⟨v,b,rfl⟩,Y_append _ _⟩
  rintro ⟨f,g,a,⟨v,b,rfl⟩,t⟩
  obtain ⟨u,z,rfl⟩ := a.word
  have e : FreeGroup.mk w = FreeGroup.mk (u++v) := by
    apply schreier_inj
    rw [schreier_word,schreier_word,t,Y_append]
  have s := congrArg FreeGroup.toWord e
  rw [FreeGroup.toWord_mk,FreeGroup.isReduced_iff_reduce_eq.mp h,FreeGroup.toWord_mk] at s
  rw [s]
  exact (show Ordered (u++v) from ⟨u,v,rfl,z,b⟩).sub FreeGroup.reduce.red.sublist


/-- Ignore zero levels. All occurrences of minus one must precede all ones. -/
def fits : Walk → Bool
  | [] => true
  | (i,d)::w => if i= -1 ∨ i=0 then fits w else decide (out ((i,d)::w) = [])

theorem fits_iff (w : Walk) : fits w=true ↔ Ordered w := by
  induction w with
  | nil => exact ⟨fun _ => ⟨[],[],rfl,by simp [Low],rfl⟩,fun _ => rfl⟩
  | cons p w ih =>
    obtain ⟨i,d⟩ := p
    rw [fits]
    split
    next t =>
      rw [ih]
      constructor
      · rintro ⟨u,v,rfl,a,b⟩
        refine ⟨(i,d)::u,v,rfl,?_,b⟩
        intro j e h
        rcases List.mem_cons.mp h with h|h
        · rw [(Prod.mk.inj h).1]; exact t
        exact a j e h
      · exact fun h => h.sub (List.sublist_cons_of_sublist _ (List.Sublist.refl _))
    next t =>
      rw [decide_eq_true_eq]
      constructor
      · exact fun h => ⟨[],_,rfl,by simp [Low],h⟩
      rintro ⟨u,v,e,a,b⟩
      cases u with
      | nil => rwa [e,List.nil_append]
      | cons q u =>
        have f := (List.cons.inj e).1
        exact (t (a i d (by simp [f]))).elim

theorem bad_order {w : Walk} (h : FreeGroup.IsReduced w) (t : fits w=false)
    (e : zero (Y w)) : probe (Y w)≠1 ∧ rho (probe (Y w))=1 := by
  apply witness (word_base _) e
  intro s
  exact Bool.false_ne_true (t.symm.trans ((fits_iff _).mpr ((ordered_iff h).mpr s)))

theorem faithful_iff_fits :
    Function.Injective rho ↔
      ∀ w : Walk, FreeGroup.IsReduced w → (zero (Y w) ↔ fits w=true) := by
  constructor
  · intro f w h
    rw [fits_iff,ordered_iff h]
    exact faithful_iff_split.mp f _ (word_base w)
  intro f
  apply faithful_iff_zero.mpr
  intro w a e
  have t := (ordered_iff a.2.1).mp ((fits_iff _).mp ((f w a.2.1).mp e))
  exact (a.witness e).1 t.one
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
