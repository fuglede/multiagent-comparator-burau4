import Proofs.CompassCrestRise

/-! Negative pivots can delay the middle entry. The first step controls the sign after the second. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open Col

variable {v : Col} {h i a b m k : ℤ}

theorem fall_face (f : Face v h a) (l : Lag v h a m) (d : Bool) (hk : 0 < k) :
    Face (Col.step (pivot d (-k) v)) (h+1) a := by
  apply lower _ (show Mark (pivot d (-k) v).c h a by cases d <;> exact f.c) f.ne
  cases d
  · exact (l.cap.shift (-k)).mono (by omega)
  · exact (f.x.shift (-k)).cap.mono (by omega)

theorem Good.straight (g : Good v m) (hk : 2 ≤ k) :
    Good (Col.step (Col.step (pivot false (-k) v))) (k+1) := by
  obtain ⟨h,a,f,l⟩ := g
  have t := fall_face f l false (by omega : 0 < k)
  have y : Mark (Col.step (pivot false (-k) v)).y (k+h) (-a) := by
    change Mark (T (- -k)*v.x) _ _
    rw [neg_neg]
    exact f.x.shift k
  have s := higher y t.c (neg_ne_zero.mpr f.ne) (by omega)
  refine ⟨_,_,s,.inr ⟨_,_,t.x,.inr ⟨by omega,by omega,?_⟩⟩⟩
  exact mul_self_pos.mpr (neg_ne_zero.mpr f.ne)

theorem switch_tie (f : Face v h a) (y : Mark v.y h b) (p : 0 < a*b) :
    Stable (Col.step v) := by
  have t := face y f.c (reinforce p)
  intro n
  refine ⟨_,_,t,.inr ⟨_,_,f.x,.inl ⟨by omega,?_⟩⟩⟩
  rw [mul_neg,neg_lt_zero,add_mul,mul_comm b]
  exact add_pos (mul_self_pos.mpr f.ne) p

theorem switch_far (f : Face v h a) (y : Mark v.y i b) (p : a*b < 0) (e : h < i) :
    Good (Col.step v) (i+2-h) := by
  have hb : b ≠ 0 := by intro t; simp [t] at p
  have t := higher y f.c hb e
  refine ⟨_,_,t,.inr ⟨_,_,f.x,.inr ⟨by omega,by omega,?_⟩⟩⟩
  rwa [mul_neg,mul_comm,neg_pos]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
