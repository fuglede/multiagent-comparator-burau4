import Proofs.CompassBalanceTie

/-! The doubled crossing with a negative even pivot preserves both cases of the invariant. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

variable {v : Col} {h i a b c k : ℤ}

theorem even_jump (f : Double v (h+1) a c) (y : Mark v.y i (-b))
    (hb : b≠0) (e : h+1 < i) (r : (i-h)%2=0)
    (p : Wedge a b) : Control (Col.step v) := by
  have g := higher y f.c.mark (neg_ne_zero.mpr hb) e
  exact from_even g f.x.mark (by omega) (by omega) p.flip

theorem preparatory (f : Face v h a) (z : Jet v.c h a c) (hk : 2 ≤ k) :
    Double (Col.step (pivot true (-k) v)) (h+1) a (c+a) :=
  lagging (v:=pivot true (-k) v) ((f.x.shift (-k)).cap.mono (by omega)) z

theorem Control.fall (r : Control v) (hk : 2 ≤ k) (even : 2 ∣ k) :
    Control (Col.step (Col.step (pivot true (-k) v))) := by
  obtain ⟨h,a,f,y⟩ := r
  let u := Col.step (pivot true (-k) v)
  have e : u.y=T k*v.y := by change T (- -k)*v.y = _; rw [neg_neg]
  obtain ⟨c,z⟩ := jet f.c
  have g := preparatory f z hk
  change Control (Col.step u)
  rcases y with n|⟨i,b,_,hb,t,l⟩
  · apply restart g f.ne
    rw [e,n,mul_zero]
    exact cap_zero _
  have s : Mark u.y (k+i) (-b) := by rw [e]; exact t.shift k
  rcases lt_trichotomy (k+i) h with w|w|w
  · exact restart g f.ne (s.cap.mono (by omega))
  · have q : Wedge a b := by rcases l with l|l; exact l.2; omega
    exact reset g f.ne (by rwa [show h+1-1=k+i by omega]) q.1
  rcases l with ⟨p,q⟩|⟨p,c',d,z',j,m⟩
  · exact even_jump g s hb (by omega) (by omega) q
  have j' : Jet u.y (k+i) (-b) (-d) := by rw [e]; exact j.shift k
  have g' := preparatory f z' hk
  by_cases t : k+i=h+1
  · rw [t] at j'
    exact tied g' j' f.ne m
  exact jump_odd g' j' f.ne hb (by omega) (by omega) m

theorem Control.switch (r : Control v) (hk : k≠0) (even : 2 ∣ k) :
    Control (Col.step (Col.step (pivot true k v))) := by
  rcases lt_or_gt_of_ne hk with e|e
  · rw [← neg_neg k]
    exact r.fall (by omega) (dvd_neg.mpr even)
  exact r.rise e

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
