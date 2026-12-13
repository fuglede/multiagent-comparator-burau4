import Proofs.CompassGateSix

/-! A missing alternating subsequence gives a factorization into adjacent vertex groups. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def Avoid (p : List ℤ) (w : Walk) := ¬ p.Sublist (w.map Prod.fst)

theorem peel {w : Walk} {i j : ℤ} {l : List ℤ} (e : i≠j) (h : Avoid (i::j::l) w) :
    ∃ u v, w=u++v ∧ Avoid [i] u ∧ Avoid (j::l) v := by
  induction w with
  | nil => exact ⟨[],[],rfl,by simp [Avoid],by simp [Avoid]⟩
  | cons p w ih =>
    by_cases t : p.1=i
    · refine ⟨[],_,rfl,by simp [Avoid],?_⟩
      intro a
      rw [List.map_cons,t,List.sublist_cons_iff] at a
      rcases a with a|⟨r,q,_⟩
      · apply h
        rw [List.map_cons,t]
        exact a.cons_cons _
      exact e (List.cons.inj q).1.symm
    obtain ⟨u,v,rfl,a,b⟩ := ih (fun q => h (q.cons _))
    exact ⟨p::u,v,rfl,by simpa [Avoid,Ne.symm t] using a,b⟩

def Side (i : ℤ) (x : F2) := if i=1 then Left x else x ∈ H

theorem single_side {w : Walk} {i : ℤ} (t : i=1 ∨ i= -1) (g : Three w)
    (r : FreeGroup.IsReduced w) (a : Avoid [i] w) : Side i (Y w) := by
  have v (j : ℤ) (d : Bool) (b : (j,d)∈w) : j≠i ∧ -1≤j ∧ j≤1 := by
    refine ⟨?_,g (j,d) b⟩
    rintro rfl
    exact a (List.singleton_sublist.mpr (List.mem_map.mpr ⟨_,b,rfl⟩))
  rw [Side]
  split
  · apply (left_levels r).mpr
    intro j d b
    have := v j d b
    omega
  refine ⟨w,(off_iff _).mpr ?_,rfl⟩
  intro j d b
  have := v j d b
  omega

theorem peel_side {w : Walk} {i j : ℤ} {l : List ℤ} (e : i≠j) (t : i=1 ∨ i= -1)
    (g : Three w) (r : FreeGroup.IsReduced w) (a : Avoid (i::j::l) w) :
    ∃ x v, Y w=x*Y v ∧ Side i x ∧ Three v ∧ FreeGroup.IsReduced v ∧ Avoid (j::l) v := by
  obtain ⟨u,v,rfl,b,c⟩ := peel e a
  exact ⟨_,v,Y_append _ _,single_side t (fun p h => g p (List.mem_append_left _ h))
    (r.infix ⟨[],v,rfl⟩) b,fun p h => g p (List.mem_append_right _ h),r.infix ⟨u,[],by simp⟩,c⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
