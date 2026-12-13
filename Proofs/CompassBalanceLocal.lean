import Proofs.CompassBalanceRoute

/-! Two sufficient conditions on a signed pivot and the difference of the two neighboring shifts. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

def Allowed (k l : ℤ) :=
  k≠0 ∧ (l < k+max k 0 ∨ (l=k ∧ k<0) ∨ (k≤ -2 ∧ 2 ∣ l-k))

variable {v : Col} {h a k l : ℤ}

theorem fresh (f : Face v h a) (n : k≠0) (t : Col.Cap v.y (h+k+max k 0-1)) :
    Control (twice k v) := by
  rcases lt_or_gt_of_ne n with u|u
  · obtain ⟨c,x⟩ := jet ((f.x.shift k).pad (by omega : k+h < h))
    obtain ⟨b,y⟩ := jet f.c
    have g := refresh (v:=change k v) x y
    apply restart g (by simpa using f.ne)
    exact (t.shift (-k)).mono (by omega)
  obtain ⟨c,x⟩ := jet (f.x.shift k)
  obtain ⟨b,y⟩ := jet (f.c.pad (by omega : h < k+h))
  have g := refresh (v:=change k v) x y
  apply restart g (by simpa using f.ne)
  exact (t.shift (-k)).mono (by omega)

theorem matched (r : Control v) (e : k<0) :
    Control (twice k (delay k v)) := by
  obtain ⟨h,a,f,y⟩ := r
  let u := Col.step (change k (delay k v))
  have same : u.y=v.y := by
    change T (-k)*(T k*v.y) = _
    rw [← mul_assoc,← T_add,neg_add_cancel,T_zero,one_mul]
  obtain ⟨c,x⟩ := jet ((f.x.shift k).pad (by omega : k+h < h))
  obtain ⟨b,z⟩ := jet f.c
  have g : Double u (h+1) a (c+(b+a)) := by
    simpa only [zero_add,add_zero] using refresh (v:=change k (delay k v)) x z
  change Control (Col.step u)
  rcases y with n|⟨i,d,hi,_,t,q⟩
  · apply restart g f.ne
    rw [same,n]
    exact cap_zero _
  by_cases a' : i=h
  · have w : Wedge a d := by rcases q with q|q; exact q.2; omega
    exact reset g f.ne (by rwa [same,show h+1-1=i by omega]) w.1
  apply restart g f.ne
  rw [same]
  exact t.cap.mono (by omega)

theorem Control.follow (r : Control v) (t : Allowed k l) :
    Control (twice k (delay l v)) := by
  rcases t with ⟨n,t|⟨rfl,e⟩|⟨a,b⟩⟩
  · obtain ⟨h,a,f,y⟩ := r.bound
    have z : Face (delay l v) h a := ⟨f.x,f.c,f.ne⟩
    exact fresh z n ((y.shift l).mono (by omega))
  · exact matched r e
  exact route r a b

theorem Allowed.plain (h : k≠0) (t : 0<k ∨ 2 ∣ k) : Allowed k 0 := by
  unfold Allowed
  omega

theorem first_follow (n : k≠0) (s : ℤ) :
    Control (twice k (delay s (Col.step Col.seed))) := by
  have z : Face (delay s (Col.step Col.seed)) 1 1 := ⟨first.x,first.c,first.ne⟩
  apply fresh z n
  change Col.Cap (T s*0) _
  rw [mul_zero]
  exact cap_zero _

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
