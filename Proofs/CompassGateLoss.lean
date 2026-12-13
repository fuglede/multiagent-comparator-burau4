import Proofs.CompassGateCeiling

/-! A straight continuation or a non-unit power loses at least one degree of width. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open Col

variable {v : Col} {h i j k : ℤ}

def cost (k : ℤ) := 2*|k|+1
def charge (k : ℤ) := if k<0 then -k else k+1

theorem charges (hk : k≠0) : charge k+charge (-k) = cost k := by
  simp only [charge,cost,abs_eq_max_neg]; split_ifs <;> omega

theorem Bound.pivot_step (a : Bound v h) (d : Bool) (_hk : k≠0) :
    Bound (Col.step (pivot d k v)) (h+charge k) := by
  have t : k+1 ≤ charge k ∧ -k ≤ charge k ∧ 0 < charge k := by
    unfold charge; split <;> omega
  apply bound_step
  · cases d
    · exact (a.x.shift (-k)).mono (by omega)
    · exact (a.y.shift (-k)).mono (by omega)
  · cases d
    · exact (a.y.shift k).mono (by omega)
    · exact (a.x.shift k).mono (by omega)
  cases d <;> exact a.c.mono (by omega)

theorem loss (a : State v h) (d : Bool)
    (t : (d=false ∧ 0<k) ∨ (d=true ∧ k ≤ -2)) :
    Bound (Col.step (pivot d k v)) (h+charge k-1) := by
  rcases t with ⟨rfl,e⟩|⟨rfl,e⟩
  · rw [charge,ite_eq_right (by omega : ¬k<0)]
    exact bound_step ((a.x.shift (-k)).cap.mono (by omega))
      ((a.y.shift k).mono (by omega)) (a.c.cap.mono (by omega))
  · rw [charge,ite_eq_left (by omega : k<0)]
    exact bound_step ((a.y.shift (-k)).mono (by omega))
      ((a.x.shift k).cap.mono (by omega)) (a.c.cap.mono (by omega))

theorem Budget.next (a : Budget v h) (d : Bool) (hk : k≠0) :
    Budget (Col.step (pivot d k v)) (h+cost k) := by
  obtain ⟨i,j,f,g,e⟩ := a
  have := charges hk
  exact ⟨_,_,f.pivot_step d hk,by rw [dual_step,dual_pivot]; exact g.pivot_step d (neg_ne_zero.mpr hk),by omega⟩

theorem Span.loss (a : Span v h) (d : Bool) (hk : k≠0)
    (t : ¬(d=true ∧ (k=1 ∨ k= -1))) :
    Budget (Col.step (pivot d k v)) (h+cost k-1) := by
  obtain ⟨i,j,f,g,e⟩ := a
  have := charges hk
  have u := (bound_of_state f).pivot_step d hk
  have w := (bound_of_state g).pivot_step d (neg_ne_zero.mpr hk)
  by_cases b : (d=false ∧ 0<k) ∨ (d=true ∧ k ≤ -2)
  · exact ⟨_,_,Gate.loss f d b,by rw [dual_step,dual_pivot]; exact w,by omega⟩
  have c : (d=false ∧ 0< -k) ∨ (d=true ∧ -k ≤ -2) := by
    cases d <;> simp at t b ⊢ <;> omega
  exact ⟨_,_,u,by rw [dual_step,dual_pivot]; exact Gate.loss g d c,by omega⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
