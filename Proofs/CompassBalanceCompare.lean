import Proofs.CompassBalanceInfinite

/-! The larger Laurent width picks the orientation and the height difference picks the displacement. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

structure LevelAt (v : Col) (h : ℤ) : Prop where
  x : Col.Peak v.x h
  c : Col.Peak v.c h

def Paired (v : Col) := ∃ h i m n, LevelAt v h ∧ LevelAt v.dual i ∧
  Col.Cap v.y m ∧ Col.Cap v.dual.y n ∧ m+n<h+i

variable {v : Col} {h i k : ℤ} {d : Bool}

theorem same_level {a : ℤ} (f : Face v h a) : LevelAt v h :=
  ⟨f.x.peak (neg_ne_zero.mpr f.ne),f.c.peak f.ne⟩

theorem paired_of_state (u : State v h) (s : State v.dual i) : Paired v :=
  ⟨_,_,_,_,⟨u.x,u.c⟩,⟨s.x,s.c⟩,u.y,s.y,by omega⟩

theorem Paired.unique (p : Paired v) (q : Paired (pivot d k v)) : d=false ∧ k=0 := by
  obtain ⟨h,i,m,n,a,b,x,y,t⟩ := p
  obtain ⟨j,l,_,_,r,s,_⟩ := q
  rw [dual_pivot] at s
  have hj : h=j := by cases d <;> exact a.c.unique r.c
  have il : i=l := by cases d <;> exact b.c.unique s.c
  cases d
  · have u := (a.x.shift (-k)).unique r.x
    exact ⟨rfl,by omega⟩
  have u := r.x.le (x.shift (-k))
  have w := s.x.le (y.shift (- -k))
  omega

theorem Loose.first (p : Loose v) (a : LevelAt v h) (e : 3≤|k|) (t : 3 ∣ k) (d : Bool) :
    ∃ i, h < i ∧ LevelAt (Col.step (pivot d k v)) i := by
  rw [abs_eq_max_neg] at e
  cases d
  · rcases p with ⟨j,b,f,y⟩|⟨j,i,b,c,f,y,_,s,q⟩
    · have h' := a.c.unique (f.c.peak f.ne)
      by_cases z : 0<k
      · obtain ⟨_,_,g,u⟩ := rise_face f y (by omega : 2≤k)
        exact ⟨_,by omega,same_level u⟩
      exact ⟨_,by omega,same_level
        (Crest.lower (v:=pivot false k v) ((y.cap.shift k).mono (by omega)) f.c f.ne)⟩
    have h' := a.c.unique (f.c.peak f.ne)
    by_cases z : k+i<j
    · exact ⟨_,by omega,same_level
        (Crest.lower (v:=pivot false k v) ((y.shift k).cap.mono (by omega)) f.c f.ne)⟩
    have ne : c≠0 := by intro u; simp [u] at s
    have g := higher (v:=pivot false k v) (y.shift k) f.c ne (by omega)
    exact ⟨_,by omega,same_level g⟩
  have f : ∃ j b, Face v j b := by
    obtain ⟨_,_,f,_⟩|⟨_,_,_,_,f,_⟩ := p <;> exact ⟨_,_,f⟩
  obtain ⟨j,b,f⟩ := f
  have h' := a.c.unique (f.c.peak f.ne)
  by_cases z : 0<k
  · have g := higher (v:=pivot true k v) (f.x.shift k) f.c (neg_ne_zero.mpr f.ne) (by omega)
    exact ⟨_,by omega,same_level g⟩
  have g := Crest.lower (v:=pivot true k v) ((f.x.shift k).cap.mono (by omega)) f.c f.ne
  exact ⟨_,by omega,same_level g⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
