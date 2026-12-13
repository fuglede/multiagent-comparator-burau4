import Proofs.CompassCrestLag

/-! Positive pivots retain a leading coefficient even at a tie with a delayed entry. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open Col

variable {v : Col} {h i a b m k : ℤ}

theorem reinforce (p : 0 < a*b) : a+b ≠ 0 := by
  intro e
  have t : b = -a := by omega
  rw [t,mul_neg] at p
  exact (not_lt.mpr (mul_self_nonneg a)) (neg_pos.mp p)

theorem rise_face (f : Face v h a) (l : Lag v h a m) (hk : 2 ≤ k) :
    ∃ i b, h < i ∧ Face (Col.step (pivot false k v)) i b := by
  let w := pivot false k v
  have c : Mark w.c h a := f.c
  rcases l with e|⟨j,r,t,u⟩
  · have y : Col.Cap w.y (h-1) := by
      change Col.Cap (T k*v.y) _
      rw [e,mul_zero]
      exact cap_zero _
    exact ⟨_,_,by omega,lower y c f.ne⟩
  have y : Mark w.y (k+j) r := t.shift k
  rcases lt_trichotomy (k+j) h with d|d|d
  · exact ⟨_,_,by omega,lower (y.cap.mono (by omega)) c f.ne⟩
  · rw [d] at y
    exact ⟨_,_,by omega,face y c (reinforce (by omega))⟩
  · have hr : r≠0 := by intro e; rw [e,mul_zero] at u; omega
    exact ⟨_,_,by omega,higher y c hr d⟩

theorem Good.rise (g : Good v m) (d : Bool) (hk : 2 ≤ k) :
    Live (Col.step (pivot d k v)) := by
  obtain ⟨h,a,f,l⟩ := g
  cases d
  · obtain ⟨i,b,e,t⟩ := rise_face f l hk
    exact ⟨_,_,t,(f.x.shift (-k)).cap.mono (by omega)⟩
  · have t := higher (v := pivot true k v) (f.x.shift k) f.c (neg_ne_zero.mpr f.ne)
      (by omega)
    exact ⟨_,_,t,(l.cap.shift (-k)).mono (by omega)⟩

theorem Good.rise_block (g : Good v m) (d : Bool) (hk : 2 ≤ k) {j : ℕ} (hj : 2 ≤ j) :
    Stable (Col.run j (pivot d k v)) := by
  rw [show j=j-1+1 by omega,Col.run,Function.iterate_succ_apply]
  exact (g.rise d hk).more (by omega : 0 < j-1)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
