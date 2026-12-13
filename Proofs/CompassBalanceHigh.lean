import Proofs.CompassBalanceFilter

/-! A copied entry ahead of the other two can be safe at nonconstant spacings. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

def Ahead (v : Col) := ∃ h i a b, Face v h a ∧ Mark v.y i b ∧ h < i ∧
  a*b<0 ∧ ¬3 ∣ i-h

def Prepared (v : Col) := ∃ h a b, Face v h a ∧ Mark v.y (h-1) b ∧ a*b<0

def Loose (v : Col) := Good v 0 ∨ Ahead v

variable {v : Col} {h i a b k : ℤ}

theorem ahead_next (f : Face v h a) (y : Mark v.y i b) (p : 0 < a*b) :
    Crest.Live (Col.step v) := by
  have n : b≠0 := by intro e; simp [e] at p
  rcases lt_trichotomy i h with t|t|t
  · exact ⟨_,_,Crest.lower (y.cap.mono (by omega)) f.c f.ne,f.x.cap.mono (by omega)⟩
  · subst i
    exact ⟨_,_,face y f.c (reinforce p),f.x.cap.mono (by omega)⟩
  exact ⟨_,_,higher y f.c n t,f.x.cap.mono (by omega)⟩

theorem Ahead.switch (r : Ahead v) (e : 3≤|k|) :
    Crest.Live (Col.step (Col.step (pivot true k v))) := by
  obtain ⟨h,i,a,b,f,y,t,p,_⟩ := r
  have n : b≠0 := by intro z; simp [z] at p
  rw [abs_eq_max_neg] at e
  let u := Col.step (pivot true k v)
  have w : Mark u.y (-k+i) b := y.shift _
  by_cases s : 0<k
  · have g : Face u (k+h+1) (-a) :=
      higher (v:=pivot true k v) (f.x.shift k) f.c (neg_ne_zero.mpr f.ne) (by omega)
    exact ahead_next g w (by rw [neg_mul]; omega)
  have g : Face u (h+1) a :=
    Crest.lower (v:=pivot true k v) ((f.x.shift k).cap.mono (by omega)) f.c f.ne
  exact ⟨_,_,higher w g.c n (by omega),g.x.cap.mono (by omega)⟩

theorem Ahead.straight (r : Ahead v) (d : 3 ∣ k) :
    Crest.Live (Col.step (Col.step (pivot false k v))) := by
  obtain ⟨h,i,a,b,f,y,t,p,q⟩ := r
  have n : b≠0 := by intro z; simp [z] at p
  let u := Col.step (pivot false k v)
  have w : Mark u.y (-k+h) (-a) := f.x.shift _
  rcases lt_trichotomy (k+i) h with s|s|s
  · have g : Face u (h+1) a :=
      Crest.lower (v:=pivot false k v) ((y.shift k).cap.mono (by omega)) f.c f.ne
    exact ⟨_,_,higher w g.c (neg_ne_zero.mpr f.ne) (by omega),g.x.cap.mono (by omega)⟩
  · omega
  have g : Face u (k+i+1) b := higher (v:=pivot false k v) (y.shift k) f.c n s
  exact ahead_next g w (by rw [mul_neg,mul_comm b]; omega)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
