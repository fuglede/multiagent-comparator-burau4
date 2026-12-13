import Proofs.CompassCrestResidue

/-! Two crossings after a change of orientation preserve the signed congruence. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open Col

variable {v : Col} {m i h a b k : ℤ}

theorem lane_tie (f : Face v h a) (y : Mark v.y h b) (p : 0 < a*b) (m : ℤ) :
    Lane m (Col.step v) := by
  have t := face y f.c (reinforce p)
  refine ⟨_,_,t,.inr ⟨_,_,f.x,by omega,.inl ⟨?_,?_⟩⟩⟩
  · rw [show h+1-h-1=0 by omega]; exact dvd_zero m
  rw [mul_neg,neg_lt_zero,add_mul,mul_comm b]
  exact add_pos (mul_self_pos.mpr f.ne) p

theorem Lane.down (l : Lane m v) (hm : 3 ≤ m) (t : m ∣ k) (hk : 0 < k) :
    Lane m (Col.step (Col.step (pivot true (-k) v))) := by
  obtain ⟨h,a,f,r⟩ := l
  let u := Col.step (pivot true (-k) v)
  have w : Face u (h+1) a :=
    lower (v := pivot true (-k) v) ((f.x.shift (-k)).cap.mono (by omega)) f.c f.ne
  have low (b : Col.Cap u.y h) : Lane m (Col.step u) :=
    (show Live u from ⟨_,_,w,by rwa [add_sub_cancel_right]⟩).lane m
  rcases r with e|⟨j,b,z,hj,p⟩
  · apply low
    change Col.Cap (T (- -k)*v.y) _
    rw [e,mul_zero]
    exact cap_zero _
  have y : Mark u.y (k+j) b := by
    change Mark (T (- -k)*v.y) _ _
    rw [neg_neg]; exact z.shift k
  rcases lt_trichotomy (k+j) (h+1) with e|e|e
  · exact low (y.cap.mono (by omega))
  · rw [e] at y
    exact lane_tie w y (p.tie t hm (by omega)) m
  · have s := higher y w.c p.ne e
    refine ⟨_,_,s,.inr ⟨_,_,w.x,by omega,?_⟩⟩
    rw [show k+j+1-(h+1)=k-(h-j) by omega]
    exact p.flip t

theorem Lane.up (l : Lane m v) (hk : 0 < k) :
    Live (Col.step (pivot true k v)) := by
  obtain ⟨_,_,f,y⟩ := l.live
  have t := higher (v := pivot true k v) (f.x.shift k) f.c (neg_ne_zero.mpr f.ne) (by omega)
  exact ⟨_,_,t,(y.shift (-k)).mono (by omega)⟩

theorem Lane.switch (l : Lane m v) (hm : 3 ≤ m) (t : m ∣ k) (hk : k≠0) :
    Lane m (Col.step (Col.step (pivot true k v))) := by
  rcases lt_or_gt_of_ne hk with e|e
  · rw [← neg_neg k]
    exact l.down hm (dvd_neg.mpr t) (by omega)
  exact (l.up e).lane m

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
