import Proofs.CompassGateRange

/-! In either Laurent direction all four transverse entries share a positive second ratio. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def Tip (f : R) (k : ℤ) := ∃ i a, Top f i a k

theorem Tip.mul {f g : R} {k l : ℤ} (h : Tip f k) (t : Tip g l) :
    Tip (f*g) (k+l) := by
  obtain ⟨_,_,a⟩ := h
  obtain ⟨_,_,b⟩ := t
  exact ⟨_,_,a.mul b⟩

theorem tip_T (i : ℤ) : Tip (T i) 0 := ⟨_,_,top_T i⟩

theorem Tip.ne {f : R} {k : ℤ} (h : Tip f k) : f≠0 := by
  obtain ⟨i,a,h⟩ := h
  intro t
  exact h.nz (by rw [← h.first,t]; simp)

def Rim (a b c d : R) :=
  ∃ k, 0<k ∧ Tip a k ∧ Tip b k ∧ Tip c k ∧ Tip d k

theorem Stage.rim {A : M} (h : Stage A) (u : A 1 2≠0 ∨ A 2 1≠0) :
    Rim (A 1 1) (A 1 2) (A 2 1) (A 2 2) := by
  rcases h with ⟨i,rfl⟩|⟨i,j,w,t,rfl⟩
  · simp [diagonalStep] at u
  obtain ⟨p,q,r,s⟩ := step_entries i j (front w)
  rw [p,q,r,s]
  obtain ⟨a,c⟩ := Spectrum.column t (Or.inl rfl)
  obtain ⟨b,d⟩ := Spectrum.column t (Or.inr rfl)
  have f : 0 ≤ defects w := by
    clear t u p q r s a b c d
    induction w with
    | nil => simp [defects]
    | cons k w ih =>
      simp only [defects,List.map_cons,List.sum_cons,Spectrum.loss] at *
      split <;> omega
  refine ⟨defects w+1,by omega,?_,?_,?_,_,_,d⟩
  · exact ⟨_,_,by simpa only [zero_add,add_zero] using ((top_T i).mul a).mul (top_T j)⟩
  · exact ⟨_,_,by simpa only [zero_add] using (top_T i).mul b⟩
  · exact ⟨_,_,by simpa only [add_zero] using c.mul (top_T j)⟩

structure Sheet (a b c d : R) : Prop where
  range : Wide a b c d
  hi : Rim a b c d
  lo : Rim (invert a) (invert b) (invert c) (invert d)

theorem Stage.sheet {A : M} (h : Stage A) (u : A 1 2≠0 ∨ A 2 1≠0)
    (e : mom 0 (A 2 2) = 1) : Sheet (A 1 1) (A 1 2) (A 2 1) (A 2 2) := by
  exact ⟨h.range u e,h.rim u,h.bar.rim (by simpa using u)⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
