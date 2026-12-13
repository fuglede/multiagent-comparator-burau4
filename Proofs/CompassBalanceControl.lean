import Proofs.CompassBalanceDouble

/-! A positive determinant at odd lag and two strict inequalities at even lag. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

def Wedge (a b : ℤ) := 0 < a*(a-b) ∧ 0 < b*(a+b)

def Crossed (v : Col) (h i a b : ℤ) :=
  ∃ c d : ℤ, Jet v.c h a c ∧ Jet v.y i (-b) (-d) ∧ 0 < c*b-a*d

def BalanceAt (v : Col) (h i a b : ℤ) :=
  i ≤ h ∧ b≠0 ∧ Mark v.y i (-b) ∧
   (((h-i)%2=0 ∧ Wedge a b) ∨ ((h-i)%2=1 ∧ Crossed v h i a b))

def Control (v : Col) :=
  ∃ h a, Face v h a ∧ (v.y=0 ∨ ∃ i b, BalanceAt v h i a b)

variable {v : Col} {h i a b c d : ℤ}

theorem Wedge.flip (u : Wedge a b) : Wedge (-b) a := by
  rw [Wedge,show -b*(-b-a) = b*(a+b) by ring,show a*(-b+a) = a*(a-b) by ring]
  exact ⟨u.2,u.1⟩

theorem wedge_drop (ha : a≠0) (e : 0 < c*a-a*d) : Wedge (c+a-d) a := by
  have p := mul_self_pos.mpr ha
  have u : a*(c+a-d)>0 := by nlinarith
  exact ⟨by rw [show c+a-d-a=c-d by ring]; nlinarith [sq_nonneg (c-d)],by nlinarith⟩

theorem from_odd (f : Face v h a) (z : Jet v.c h a c)
    (y : Jet v.y i (-b) (-d)) (e : (h-i)%2=1) (t : i≤h)
    (hb : b≠0) (p : 0 < c*b-a*d) : Control v :=
  ⟨_,_,f,.inr ⟨i,b,t,hb,y.mark,.inr ⟨e,c,d,z,y,p⟩⟩⟩

theorem from_even (f : Face v h a) (y : Mark v.y i (-b))
    (e : (h-i)%2=0) (t : i≤h) (p : Wedge a b) : Control v :=
  ⟨_,_,f,.inr ⟨i,b,t,fun q => by have := p.2; simp [q] at this,y,.inl ⟨e,p⟩⟩⟩

theorem Control.bound (r : Control v) :
    ∃ h a, Face v h a ∧ Col.Cap v.y h := by
  obtain ⟨h,a,f,y⟩ := r
  refine ⟨_,_,f,?_⟩
  rcases y with e|⟨_,_,t,_,g,_⟩
  · rw [e]; exact cap_zero h
  exact g.cap.mono t

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
