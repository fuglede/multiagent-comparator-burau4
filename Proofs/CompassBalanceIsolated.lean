import Proofs.CompassBalanceSquares

/-! A single crossing between longer runs moves the copied entry outside the tie range. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

open Gate

def Ready (v : Col) := ∃ h a, Face v h a ∧
  (v.y=0 ∨ ∃ b, Mark v.y (h-1) b ∧ a*b<0)

def Isolated (v : Col) (m : ℤ) := ∃ h a, Face v h a ∧
  (Col.Cap v.y (h-m-1) ∨ ∃ i b, Mark v.y i b ∧ b≠0 ∧ h < i ∧ i < h+m)

variable {v : Col} {m k : ℤ} {n : ℕ} {d : Bool}

theorem Ready.good (r : Ready v) (m : ℤ) : Good v m := by
  obtain ⟨h,a,f,r⟩ := r
  refine ⟨_,_,f,?_⟩
  rcases r with e|⟨b,t,u⟩
  · exact .inl e
  exact .inr ⟨_,_,t,.inl ⟨rfl,u⟩⟩

theorem after_live (r : Crest.Live v) : Ready (Col.step v) := by
  obtain ⟨_,_,f,y⟩ := r
  refine ⟨_,_,f.next y,.inr ⟨_,by rw [add_sub_cancel_right]; exact f.x,?_⟩⟩
  rw [mul_neg,neg_lt_zero]
  exact mul_self_pos.mpr f.ne

theorem ready_after (r : Crest.Live v) (hn : 0<n) : Ready (Col.run n v) := by
  rw [show n=n-1+1 by omega,run_succ]
  apply after_live
  by_cases h : n-1=0
  · rwa [h,run_zero]
  exact (r.more (by omega : 0 < n-1) 0).live

theorem ready_start (hn : 0<n) : Ready (Col.run n origin) := by
  have t : Face (Col.step origin) 1 1 :=
    Crest.lower (v:=origin) (cap_zero _) mark_one (by decide)
  have f : Ready (Col.step origin) := ⟨_,_,t,.inl rfl⟩
  rw [show n=n-1+1 by omega,Col.run,Function.iterate_succ_apply]
  by_cases h : n-1=0
  · rw [h]; exact f
  exact ready_after (f.good 0).live (by omega : 0<n-1)

theorem Ready.single (r : Ready v) (hm : 3≤m) (ek : |k|=m) (d : Bool) :
    Isolated (Col.step (pivot d k v)) m := by
  rw [abs_eq_max_neg] at ek
  by_cases u : 0<k
  · obtain ⟨h,a,f,y⟩ := r.good 0
    cases d
    · obtain ⟨i,b,t,z⟩ := rise_face f y (by omega : 2≤k)
      exact ⟨_,_,z,.inl ((f.x.shift (-k)).cap.mono (by omega))⟩
    have z := higher (v:=pivot true k v) (f.x.shift k) f.c (neg_ne_zero.mpr f.ne) (by omega)
    exact ⟨_,_,z,.inl ((y.cap.shift (-k)).mono (by omega))⟩
  obtain ⟨h,a,f,y⟩ := r
  have t := fall_face f (show Lag v h a 0 from by
    rcases y with e|⟨_,x,q⟩
    · exact .inl e
    exact .inr ⟨_,_,x,.inl ⟨rfl,q⟩⟩) d (by omega : 0 < -k)
  rw [neg_neg] at t
  refine ⟨_,_,t,?_⟩
  cases d
  · exact .inr ⟨_,_,f.x.shift (-k),neg_ne_zero.mpr f.ne,by omega,by omega⟩
  rcases y with e|⟨b,x,q⟩
  · left
    change Col.Cap (T (-k)*v.y) _
    rw [e,mul_zero]
    exact cap_zero _
  exact .inr ⟨_,_,x.shift (-k),fun z => by simp [z] at q,by omega,by omega⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
