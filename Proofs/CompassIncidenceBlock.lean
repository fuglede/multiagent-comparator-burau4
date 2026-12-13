import Proofs.CompassIncidenceOpposite

/-! A column condition preserved by arbitrarily many separated syllables. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


namespace Col

def Ready (v : Col) := ∃ h, State v h ∧ (Peak v.y (h-1) ∨ v.y = 0)
def Both (v : Col) := Ready v ∧ Ready v.dual

def pivot (d : Bool) (k : ℤ) (v : Col) := change k (if d then v else swap v)

variable {v : Col} {h k : ℤ} {n : ℕ}

theorem dual_pivot (d : Bool) (k : ℤ) (v : Col) :
    dual (pivot d k v) = pivot d (-k) v.dual := by
  cases d <;> simp [pivot,dual,change,swap]

theorem Ready.more (a : Ready v) (hn : 0 < n) : Ready (run n v) := by
  obtain ⟨_,e,_⟩ := a
  exact ⟨_,(e.regular hn).toState,.inl (e.regular hn).exact_y⟩

theorem Regular.ready (a : Regular v h) : Ready v := ⟨_,a.toState,.inl a.exact_y⟩

theorem straight_up (a : State v h) (e : Peak v.y (h-1) ∨ v.y = 0) (hk : 2 ≤ k) :
    ∃ i, State (step (pivot false k v)) i := by
  rcases e with hy|hy
  · obtain ⟨x,c⟩ := dominant (v := pivot false k v) (hy.shift k) a.c.cap (by omega)
    exact ⟨_,x,(a.x.shift (-k)).cap.mono (by omega),c⟩
  · have u : Cap (pivot false k v).y (h-1) := by
      simp [pivot,change,swap,hy]; exact cap_zero _
    obtain ⟨x,c⟩ := dominated u a.c
    exact ⟨_,x,(a.x.shift (-k)).cap.mono (by omega),c⟩

theorem straight_down (a : State v h) (hk : 2 ≤ k) :
    ∃ i, State (step (step (pivot false (-k) v))) i := by
  have b : Cap (pivot false (-k) v).y (h-1) := (a.y.shift (-k)).mono (by omega)
  obtain ⟨x,c⟩ := dominated b a.c
  have e : Peak (step (pivot false (-k) v)).y (k+h) := by
    change Peak (T (- -k)*v.x) _
    rw [neg_neg]; exact a.x.shift k
  obtain ⟨u,w⟩ := dominant e c.cap (by omega)
  exact ⟨_,u,x.cap.mono (by omega),w⟩

theorem start_two (a : Ready v) (d : Bool) (hk : 3 ≤ |k|) :
    ∃ i, State (step (step (pivot d k v))) i := by
  obtain ⟨h,s,e⟩ := a
  rw [abs_eq_max_neg] at hk
  by_cases hp : 3 ≤ k
  · cases d
    · obtain ⟨_,u⟩ := straight_up s e (by omega : 2 ≤ k)
      exact ⟨_,u.next.toState⟩
    · exact ⟨_,(up s (by omega : 2 ≤ k)).next.toState⟩
  · have hn : 3 ≤ -k := by omega
    rw [← neg_neg k]
    cases d
    · exact straight_down s (by omega : 2 ≤ -k)
    · exact down_two s hn e

theorem Ready.block (a : Ready v) (d : Bool) (hk : 3 ≤ |k|) (hn : 3 ≤ n) :
    Ready (run n (pivot d k v)) := by
  obtain ⟨_,u⟩ := start_two a d hk
  rw [show n=n-2+1+1 by omega,run,Function.iterate_succ_apply,Function.iterate_succ_apply]
  exact (u.regular (by omega : 0 < n-2)).ready

theorem Both.block (a : Both v) (d : Bool) (hk : 3 ≤ |k|) (hn : 3 ≤ n) :
    Both (run n (pivot d k v)) := by
  refine ⟨a.1.block d hk hn,?_⟩
  rw [dual_run,dual_pivot]
  exact a.2.block d (by rwa [abs_neg]) hn

end Col

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
