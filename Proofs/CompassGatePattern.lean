import Proofs.CompassGateFour

/-! On the three central levels an unexpected zero must contain the subsequence 1,-1,1,-1. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def Three (w : Walk) := ∀ p ∈ w, -1 ≤ p.1 ∧ p.1 ≤ 1

def Pattern (w : Walk) := ∃ a b c d : Bool,
  ([(1,a),(-1,b),(1,c),(-1,d)] : Walk).Sublist w

theorem reverse_order {w : Walk} (h : Three w)
    (n : ∀ b c, ¬ ([( -1,b),(1,c)] : Walk).Sublist w) :
    ∃ u v, w=u++v ∧ out u=[] ∧ Low v := by
  induction w with
  | nil => exact ⟨[],[],rfl,rfl,by simp [Low]⟩
  | cons p w ih =>
    obtain ⟨i,d⟩ := p
    have e : -1 ≤ i ∧ i ≤ 1 := h (i,d) (by simp)
    have t : Three w := fun p a => h p (List.mem_cons_of_mem _ a)
    by_cases z : i= -1
    · subst i
      refine ⟨[],_,rfl,rfl,?_⟩
      intro j c a
      rcases List.mem_cons.mp a with a|a
      · exact .inl (Prod.mk.inj a).1
      have u : -1 ≤ j ∧ j ≤ 1 := t (j,c) a
      have f : j≠1 := by
        rintro rfl
        exact n d c ((List.singleton_sublist.mpr a).cons_cons _)
      omega
    obtain ⟨u,v,rfl,a,b⟩ := ih t (fun b c f => n b c (f.cons _))
    exact ⟨(i,d)::u,v,rfl,by rw [out,ite_eq_left (by omega),a],b⟩

theorem trimmed_shape {w : Walk} (t : Trimmed w) (g : Three w) :
    ∃ (l : Walk) (a b : Bool), w=(1,a)::(l++[(-1,b)]) := by
  obtain ⟨⟨i,a⟩,v,rfl⟩ := List.exists_cons_of_ne_nil t.nonempty
  have u := t.left i a v rfl
  have e : -1 ≤ i ∧ i ≤ 1 := g (i,a) (by simp)
  have f : i=1 := by omega
  subst i
  have h : v≠[] := by
    rintro rfl
    exact (t.right 1 a [] rfl).2 rfl
  obtain ⟨l,⟨j,b⟩,rfl⟩ : ∃ (l : Walk) (p : ℤ × Bool), v=l++[p] :=
    ⟨_,_,(List.dropLast_append_getLast h).symm⟩
  have z := t.right j b ((1,a)::l) rfl
  have q : -1 ≤ j ∧ j ≤ 1 := g (j,b) (by simp)
  exact ⟨l,a,b,by rw [show j= -1 by omega]⟩


theorem pattern_of_trimmed {w : Walk} (t : Trimmed w) (g : Three w)
    (e : zero (Y w)) : Pattern w := by
  obtain ⟨l,a,d,rfl⟩ := trimmed_shape t g
  by_contra n
  have y : Three l := fun p hp => g p (by simp [hp])
  have z : ∀ b c, ¬ ([( -1,b),(1,c)] : Walk).Sublist l := by
    intro b c h
    exact n ⟨a,b,c,d,(h.append (List.Sublist.refl [(-1,d)])).cons_cons _⟩
  obtain ⟨u,v,rfl,b,c⟩ := reverse_order y z
  have f : Four ((1,a)::((u++v)++[(-1,d)])) := by
    refine ⟨[],(1,a)::u,v++[(-1,d)],[],by simp [List.append_assoc],by simp [Low],
      by simp [out,b],?_,rfl⟩
    intro i p h
    rcases List.mem_append.mp h with h|h
    · exact c i p h
    rw [List.mem_singleton] at h
    exact .inl (Prod.mk.inj h).1
  exact Bool.false_ne_true (t.reject.symm.trans ((f.exact t.reduced).mp e))

theorem Failure.pattern {w : Walk} (f : Failure w) (h : Three w) : Pattern w := by
  obtain ⟨v,u,t,e⟩ := trim_failure f
  obtain ⟨a,b,c,d,q⟩ := pattern_of_trimmed t (fun p hp => h p (u.subset hp)) e
  exact ⟨a,b,c,d,q.trans u.sublist⟩
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
