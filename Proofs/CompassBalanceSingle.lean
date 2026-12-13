import Proofs.CompassBalanceHigh

/-! Leading signs distinguish both directions at an isolated short power. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

variable {v : Col} {k : ℤ}

theorem Prepared.ready (u : Prepared v) : Ready v := by
  obtain ⟨_,_,_,f,y,p⟩ := u
  exact ⟨_,_,f,.inr ⟨_,y,p⟩⟩

theorem Prepared.up (u : Prepared v) (e : 3≤k) (d : Bool) :
    Good (Col.step (pivot d k v)) 0 := by
  obtain ⟨h,a,b,f,y,p⟩ := u
  have n : b≠0 := by intro z; simp [z] at p
  cases d
  · have g := higher (v:=pivot false k v) (y.shift k) f.c n (by omega)
    exact ⟨_,_,g,.inr ⟨_,_,f.x.shift (-k),.inr ⟨by omega,by omega,
      by rw [mul_neg,mul_comm b]; omega⟩⟩⟩
  have g := higher (v:=pivot true k v) (f.x.shift k) f.c (neg_ne_zero.mpr f.ne) (by omega)
  exact ⟨_,_,g,.inr ⟨_,_,y.shift (-k),.inr ⟨by omega,by omega,by rw [neg_mul]; omega⟩⟩⟩

theorem Prepared.down (u : Prepared v) (e : k≤ -3) (t : 3 ∣ k) (d : Bool) :
    Ahead (Col.step (pivot d k v)) := by
  obtain ⟨h,a,b,f,y,p⟩ := u
  have g := fall_face f (show Lag v h a 0 from .inr ⟨_,_,y,.inl ⟨rfl,p⟩⟩) d
    (by omega : 0 < -k)
  rw [neg_neg] at g
  cases d
  · refine ⟨_,_,_,_,g,f.x.shift (-k),by omega,?_,by omega⟩
    rw [mul_neg,neg_lt_zero]; exact mul_self_pos.mpr f.ne
  exact ⟨_,_,_,_,g,y.shift (-k),by omega,p,by omega⟩

theorem Loose.more (u : Loose v) (e : 3≤|k|) (t : 3 ∣ k) (d : Bool) :
    Crest.Live (Col.step (Col.step (pivot d k v))) := by
  rcases u with g|g
  · rw [abs_eq_max_neg] at e
    by_cases h : 0<k
    · exact ((g.rise d (by omega : 2≤k)).next 0).live
    rw [← neg_neg k]
    cases d
    · exact (g.straight (by omega : 2≤ -k)).live
    exact (g.switch (by omega : 3≤ -k)).1
  cases d
  · exact g.straight t
  exact g.switch e

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
