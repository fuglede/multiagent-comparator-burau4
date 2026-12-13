import Proofs.CompassCrestFace

/-! A delayed entry may have arbitrary depth if its leading sign agrees with the last entry. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open Col

def Lag (v : Col) (h a m : ℤ) :=
  v.y = 0 ∨ ∃ i b, Mark v.y i b ∧
    ((i = h-1 ∧ a*b < 0) ∨ (i ≤ h+1-m ∧ i < h ∧ 0 < a*b))

def Good (v : Col) (m : ℤ) := ∃ h a, Face v h a ∧ Lag v h a m
def Stable (v : Col) := ∀ m : ℤ, Good v m
def Live (v : Col) := ∃ h a, Face v h a ∧ Col.Cap v.y (h-1)

variable {v : Col} {h a m n : ℤ}

theorem Lag.cap (l : Lag v h a m) : Col.Cap v.y (h-1) := by
  rcases l with e|⟨i,b,t,u⟩
  · rw [e]; exact cap_zero _
  · exact t.cap.mono (by omega)

theorem Good.live (g : Good v m) : Live v := by
  obtain ⟨h,a,f,l⟩ := g
  exact ⟨h,a,f,l.cap⟩

theorem Good.weaken (g : Good v m) (t : n ≤ m) : Good v n := by
  obtain ⟨h,a,f,l⟩ := g
  refine ⟨h,a,f,?_⟩
  rcases l with e|⟨i,b,x,u⟩
  · exact .inl e
  · exact .inr ⟨i,b,x,by omega⟩

theorem Live.next (g : Live v) : Stable (Col.step v) := by
  obtain ⟨h,a,f,y⟩ := g
  intro m
  refine ⟨_,_,f.next y,.inr ⟨h,-a,f.x,.inl ⟨by omega,?_⟩⟩⟩
  rw [mul_neg,neg_lt_zero]
  exact mul_self_pos.mpr f.ne

theorem Live.more (g : Live v) {j : ℕ} (hj : 0 < j) : Stable (Col.run j v) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [run_succ]
    cases j with
    | zero => exact g.next
    | succ i => exact (ih (by omega) 0).live.next

theorem start {j : ℕ} (hj : 0 < j) : Stable (Col.run j Col.seed) := by
  cases j with
  | zero => omega
  | succ j =>
    have g : Stable (Col.step Col.seed) := fun _ => ⟨_,_,first,.inl rfl⟩
    rw [Col.run,Function.iterate_succ_apply]
    by_cases h : j=0
    · subst j; exact g
    exact (g 0).live.more (by omega : 0 < j)

theorem Live.gap (g : Live v) : Gap v (-1) := by
  obtain ⟨h,a,f,t⟩ := g
  exact ⟨h,f.c.peak f.ne,t⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
