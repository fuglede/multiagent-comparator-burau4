import Proofs.CompassIncidenceBlock

/-! The final crossing run needs only one usable step, in either orientation. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


namespace Col

theorem gaps_one {k : ℤ} {v : Col} (a : Ready v) (b : Ready v.dual)
    (d : Bool) (hk : 3 ≤ k) :
    Gap (step (pivot d k v)) (-k-1) ∧ Gap (step (pivot d (-k) v.dual)) (k-1) := by
  obtain ⟨h,s,e⟩ := a
  obtain ⟨i,t,_⟩ := b
  constructor
  · cases d
    · rcases e with hy|hy
      · obtain ⟨_,c⟩ := dominant (v := pivot false k v) (hy.shift k) s.c.cap (by omega)
        exact ⟨_,c,(s.x.shift (-k)).cap.mono (by omega)⟩
      · have u : Cap (pivot false k v).y (h-1) := by
          simp [pivot,change,swap,hy]; exact cap_zero _
        exact ⟨_,(dominated u s.c).2,(s.x.shift (-k)).cap.mono (by omega)⟩
    · exact ⟨_,(up s (by omega : 2 ≤ k)).c,(s.y.shift (-k)).mono (by omega)⟩
  · have u : Cap (pivot d (-k) v.dual).y (i-1) := by
      cases d
      · exact (t.y.shift (-k)).mono (by omega)
      · exact (t.x.shift (-k)).cap.mono (by omega)
    refine ⟨_,(dominated u (by cases d <;> exact t.c)).2,?_⟩
    cases d
    · change Cap (T (- -k)*v.dual.x) _
      rw [neg_neg]; exact (t.x.shift k).cap.mono (by omega)
    · change Cap (T (- -k)*v.dual.y) _
      rw [neg_neg]; exact (t.y.shift k).mono (by omega)

theorem gap_more {n : ℕ} {v : Col} {k : ℤ} (a : Ready v) (d : Bool)
    (hn : 2 ≤ n) (hk : 3 ≤ |k|) : Gap (run n (pivot d k v)) (-1) := by
  obtain ⟨_,u⟩ := start_two a d hk
  rw [show n=n-2+1+1 by omega,run,Function.iterate_succ_apply,Function.iterate_succ_apply]
  have s := u.more (n-2)
  exact ⟨_,s.c,s.y⟩

theorem dual_dual (v : Col) : v.dual.dual = v := by
  have he (f : R) : invert (invert f) = f := by ext i; simp [invert_apply]
  simp only [dual,map_mul,invert_T,he,← mul_assoc,unit_T,one_mul]

theorem Both.reject {n : ℕ} {v : Col} {k : ℤ} (a : Both v) (d : Bool)
    (hn : 0 < n) (hk : 3 ≤ |k|) : ¬ Reach (run n (pivot d k v)).pair := by
  intro e
  have he : dual (run n (pivot d k v)) = run n (pivot d (-k) v.dual) := by
    rw [dual_run,dual_pivot]
  have no (i j : ℤ) (x : Gap (run n (pivot d k v)) i)
      (y : Gap (run n (pivot d (-k) v.dual)) j) (h : i+j+1 < 0) : False :=
    (not_le_of_gt h) (x.test (he.symm ▸ y) e).1
  by_cases hh : n=1
  · subst n
    rw [abs_eq_max_neg] at hk
    by_cases h : 3 ≤ k
    · obtain ⟨p,q⟩ := gaps_one a.1 a.2 d h
      exact no _ _ p q (by omega)
    · obtain ⟨p,q⟩ := gaps_one a.2 (by rw [dual_dual]; exact a.1) d (by omega : 3 ≤ -k)
      rw [dual_dual,neg_neg] at q
      exact no _ _ q p (by omega)
  · exact no _ _ (gap_more a.1 d (by omega) hk)
      (gap_more a.2 d (by omega) (by rwa [abs_neg])) (by decide)

end Col

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
