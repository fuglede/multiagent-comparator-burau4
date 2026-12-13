import Proofs.CompassBalanceDistant

/-! The copied entry may be shifted by any even amount before the second crossing. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

def delay (k : ℤ) (v : Col) : Col := ⟨v.x,T k*v.y,v.c⟩

def twice (k : ℤ) (v : Col) := Col.step (Col.step (change k v))

variable {v : Col} {h i k l a b : ℤ}

theorem delay_add (l k : ℤ) (v : Col) :
    delay l (delay k v) = delay (l+k) v := by simp only [delay,T_add,mul_assoc]

theorem inserted (s k : ℤ) (v : Col) :
    delay s (Col.step (pivot false s (Col.step (change k v)))) =
      twice k (delay s v) := by
  simp only [twice,delay,pivot,Bool.false_eq_true,ite_false,Col.change,Col.swap,Col.step,Col.pair,
    mul_left_comm (T s) (T (-k)),← mul_assoc,← T_add,add_neg_cancel,T_zero,one_mul]

theorem route (r : Control v) (hk : k≤ -2) (even : 2 ∣ l-k) :
    Control (twice k (delay l v)) := by
  obtain ⟨h,a,f,y⟩ := r
  let u := Col.step (change k (delay l v))
  have e : u.y=T (l-k)*v.y := by
    change T (-k)*(T l*v.y) = _
    rw [← mul_assoc,← T_add,show -k+l=l-k by omega]
  have pre (c : ℤ) (z : Jet v.c h a c) : Double u (h+1) a (c+a) :=
    lagging (v:=change k (delay l v)) ((f.x.shift k).cap.mono (by omega)) z
  obtain ⟨c,z⟩ := jet f.c
  have g := pre c z
  change Control (Col.step u)
  rcases y with n|⟨i,b,_,hb,t,q⟩
  · apply restart g f.ne
    rw [e,n,mul_zero]
    exact cap_zero _
  have s : Mark u.y (l-k+i) (-b) := by rw [e]; exact t.shift _
  rcases lt_trichotomy (l-k+i) h with w|w|w
  · exact restart g f.ne (s.cap.mono (by omega))
  · have u' : Wedge a b := by rcases q with q|q; exact q.2; omega
    exact reset g f.ne (by rwa [show h+1-1=l-k+i by omega]) u'.1
  rcases q with ⟨p,z'⟩|⟨p,c',d,z',j,m⟩
  · exact even_jump g s hb (by omega) (by omega) z'
  have j' : Jet u.y (l-k+i) (-b) (-d) := by rw [e]; exact j.shift _
  have g' := pre c' z'
  by_cases t : l-k+i=h+1
  · rw [t] at j'
    exact tied g' j' f.ne m
  exact jump_odd g' j' f.ne hb (by omega) (by omega) m

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
