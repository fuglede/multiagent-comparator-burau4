import Proofs.CompassBalanceCompare

/-! Comparison survives a final run of arbitrary positive length, including one. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

open Gate
variable {v : Col} {h i k : ℤ} {n : ℕ} {d : Bool}

theorem run_live (a : Crest.Live v) (n : ℕ) : ∃ h, State (Col.run n v) h := by
  obtain ⟨_,_,f,y⟩ := a
  exact ⟨_,(f.state y).more n⟩

theorem Loose.run (u : Loose v) (e : 3≤|k|) (t : 3 ∣ k) (d : Bool) (hn : 2≤n) :
    ∃ h, State (Col.run n (pivot d k v)) h := by
  rw [show n=n-2+1+1 by omega,Col.run,Function.iterate_succ_apply,Function.iterate_succ_apply]
  exact run_live (u.more e t d) _

theorem Paired.run (p : Paired v) (u : Loose v) (w : Loose v.dual)
    (e : 3≤|k|) (t : 3 ∣ k) (d : Bool) (hn : 0<n) :
    Paired (Col.run n (pivot d k v)) := by
  have e' : 3≤|-k| := by rwa [abs_neg]
  by_cases b : 2≤n
  · obtain ⟨_,a⟩ := u.run e t d b
    obtain ⟨_,s⟩ := w.run e' (dvd_neg.mpr t) d b
    exact paired_of_state a (by rwa [dual_run,dual_pivot])
  rw [show n=1 by omega,run_succ,run_zero]
  obtain ⟨h,i,m,l,a,b,x,y,z⟩ := p
  obtain ⟨j,g,r⟩ := u.first a e t d
  obtain ⟨o,f,s⟩ := w.first b e' (dvd_neg.mpr t) d
  unfold Paired
  rw [dual_step,dual_pivot]
  cases d
  · exact ⟨_,_,_,_,r,s,a.x.cap.shift (-k),b.x.cap.shift (- -k),by omega⟩
  exact ⟨_,_,_,_,r,s,x.shift (-k),y.shift (- -k),by omega⟩

theorem start_dual (h : 0<n) : Island n (Col.run n origin.dual) := by
  have c : Mark origin.dual.c 1 1 := by
    simpa [origin,Col.dual] using Mark.of_top (top_T 1)
  have f : Face (Col.step origin.dual) (1+1) 1 :=
    Crest.lower (v:=origin.dual) (by simp [origin,Col.dual]; exact cap_zero _) c (by decide)
  have r : Ready (Col.step origin.dual) := ⟨_,_,f,.inl (by simp [Col.step,origin,Col.dual])⟩
  rw [show n=n-1+1 by omega,Col.run,Function.iterate_succ_apply]
  by_cases e : n=1
  · subst n
    exact ⟨.inl (r.good _),by omega⟩
  exact (prepare (r.good 0).live (by omega : 0<n-1)).island _

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
