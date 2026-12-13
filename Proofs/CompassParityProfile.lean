import Proofs.CompassParitySwitch

/-! The two parity parameters may be chosen independently at a zero copied entry. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

open Gate

structure Profile (v : Col) (t u : ℤ) : Prop where
  paired : Balance.Paired v
  upper : ∃ h, Signed v h t
  lower : ∃ i, Signed v.dual i u

variable {v : Col} {k t u : ℤ} {d : Bool}

theorem Profile.start (t u : ℤ) : Profile (Col.step origin) t u := by
  have c : Mark origin.dual.c 1 1 := by
    simpa [origin,Col.dual] using Mark.of_top (top_T 1)
  have f : Face (Col.step origin.dual) (1+1) 1 :=
    Crest.lower (v:=origin.dual) (by simp [origin,Col.dual]; exact cap_zero _) c (by decide)
  refine ⟨tracks_start.1,⟨_,_,Crest.lower (v:=origin) (cap_zero _) mark_one (by decide),
    .inl rfl⟩,?_⟩
  rw [dual_step]
  exact ⟨_,_,f,.inl (by simp [Col.step,origin,Col.dual])⟩

theorem Profile.move (a : Profile v t u) (p : permit d k t) (q : permit d (-k) u) :
    Profile (Col.step (pivot d k v)) (newTag d k t) (newTag d (-k) u) := by
  obtain ⟨⟨j,l,m,n,x,y,r,s,z⟩,⟨h,f⟩,⟨i,g⟩⟩ := a
  obtain ⟨b,e,v₁⟩ := f.move p
  obtain ⟨c,w,v₂⟩ := g.move q
  refine ⟨?_,⟨_,v₁⟩,by rw [dual_step,dual_pivot]; exact ⟨_,v₂⟩⟩
  have hj := f.level.c.unique x.c
  have il := g.level.c.unique y.c
  unfold Balance.Paired
  rw [dual_step,dual_pivot]
  cases d
  · exact ⟨_,_,_,_,v₁.level,v₂.level,x.x.cap.shift (-k),y.x.cap.shift (- -k),by omega⟩
  exact ⟨_,_,_,_,v₁.level,v₂.level,r.shift (-k),s.shift (- -k),by omega⟩

theorem Profile.congr {p q : ℤ} (a : Profile v t u) (e : 2 ∣ t-p) (f : 2 ∣ u-q) :
    Profile v p q :=
  ⟨a.paired,a.upper.imp fun _ g => g.congr e,a.lower.imp fun _ g => g.congr f⟩

def Fits (d : Bool) (k t : ℤ) : Prop := if d then ¬2 ∣ k else 2 ∣ k-t

theorem Profile.stable (a : Profile v t t) (p : Fits d k t) :
    Profile (Col.step (pivot d k v)) t t := by
  have b : permit d k t ∧ permit d (-k) t := by
    cases d <;> simp [permit,Fits] at * <;> omega
  apply (a.move b.1 b.2).congr <;> unfold newTag <;> split
  all_goals cases d <;> simp [Fits] at p <;> first | omega | simp_all

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
