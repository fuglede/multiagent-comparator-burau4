import Proofs.CompassCrestBlock

/-! Two Laurent ends turn a surviving column into a rejection of the incidence equation. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open Col

variable {v : Col} {m k : ℤ} {n : ℕ} {d : Bool}

theorem Good.gap_rise (g : Good v m) (d : Bool) (hk : 2 ≤ k) :
    Gap (Col.step (pivot d k v)) (-k-1) := by
  obtain ⟨h,a,f,l⟩ := g
  cases d
  · obtain ⟨i,b,e,t⟩ := rise_face f l hk
    exact ⟨_,t.c.peak t.ne,(f.x.shift (-k)).cap.mono (by omega)⟩
  · have t := higher (v := pivot true k v) (f.x.shift k) f.c (neg_ne_zero.mpr f.ne)
      (by omega)
    exact ⟨_,t.c.peak t.ne,(l.cap.shift (-k)).mono (by omega)⟩

theorem Good.gap_fall (g : Good v m) (d : Bool) (hk : 0 < k) :
    Gap (Col.step (pivot d (-k) v)) (k-1) := by
  obtain ⟨h,a,f,l⟩ := g
  have t := fall_face f l d hk
  refine ⟨_,t.c.peak t.ne,?_⟩
  cases d
  · change Col.Cap (T (- -k)*v.x) _
    rw [neg_neg]; exact (f.x.shift k).cap.mono (by omega)
  · change Col.Cap (T (- -k)*v.y) _
    rw [neg_neg]; exact (l.cap.shift k).mono (by omega)

theorem Good.gap_two (g : Good v m) (hk : Size d k) (hn : 2 ≤ n) :
    Gap (Col.run n (pivot d k v)) (-1) := by
  unfold Size at hk
  simp only [abs_eq_max_neg] at hk
  by_cases h : 0 < k
  · exact (g.rise_block d (by omega : 2 ≤ k) hn 0).live.gap
  rw [← neg_neg k]
  cases d
  · exact (straight_fall g (by omega : 2 ≤ -k) hn).good.live.gap
  · have := hk.2 rfl
    exact (g.fall_block true (by omega : 3 ≤ -k) hn).1.gap

theorem Size.neg (h : Size d k) : Size d (-k) := by simpa [Size] using h

theorem reject (g : Good v 0) (t : Good v.dual 0) (hk : Size d k) (hn : 0 < n) :
    ¬ Reach (Col.run n (pivot d k v)).pair := by
  intro e
  have he : Col.dual (Col.run n (pivot d k v)) = Col.run n (pivot d (-k) v.dual) := by
    rw [dual_run,dual_pivot]
  have no (i j : ℤ) (x : Gap (Col.run n (pivot d k v)) i)
      (y : Gap (Col.run n (pivot d (-k) v.dual)) j) (h : i+j+1 < 0) : False :=
    (not_le_of_gt h) (x.test (he.symm ▸ y) e).1
  by_cases hh : n=1
  · subst n
    have := hk.1
    rw [abs_eq_max_neg] at this
    by_cases h : 0 < k
    · exact no _ _ (g.gap_rise d (by omega : 2 ≤ k)) (t.gap_fall d h) (by omega)
    · have a := g.gap_fall d (by omega : 0 < -k)
      rw [neg_neg] at a
      exact no _ _ a (t.gap_rise d (by omega : 2 ≤ -k)) (by omega)
  exact no _ _ (g.gap_two hk (by omega)) (t.gap_two hk.neg (by omega)) (by decide)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
