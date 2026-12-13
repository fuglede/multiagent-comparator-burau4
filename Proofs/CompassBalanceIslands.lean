import Proofs.CompassBalanceSingle

/-! Arbitrary nonzero multiples of three between short runs separated by runs of length at least three. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

open Gate

variable {v : Col} {n p : ℕ} {k : ℤ}

theorem prepare (r : Crest.Live v) (hn : 0<n) : Prepared (Col.run n v) := by
  rw [show n=n-1+1 by omega,run_succ]
  have u : Crest.Live (Col.run (n-1) v) := by
    by_cases h : n-1=0
    · rwa [h,run_zero]
    exact (r.more (by omega : 0 < n-1) 0).live
  obtain ⟨_,_,f,y⟩ := u
  refine ⟨_,_,_,f.next y,by rw [add_sub_cancel_right]; exact f.x,?_⟩
  rw [mul_neg,neg_lt_zero]; exact mul_self_pos.mpr f.ne

structure Island (n : ℕ) (v : Col) : Prop where
  any : Loose v
  long : 3≤n → Prepared v

theorem Prepared.island (r : Prepared v) (n : ℕ) : Island n v :=
  ⟨.inl (r.ready.good _),fun _ => r⟩

theorem start_island (h : 0<n) : Island n (Col.run n origin) := by
  refine ⟨.inl ((ready_start h).good _),fun t => ?_⟩
  rw [show n=n-1+1 by omega,Col.run,Function.iterate_succ_apply]
  exact prepare ((ready_start (by decide : 0<1)).good 0).live (by omega)

theorem Island.advance (r : Island p v) (e : 3≤|k|) (t : 3 ∣ k) (d : Bool)
    (h : 0<n) (s : 3≤n ∨ 3≤p) : Island n (Col.run n (pivot d k v)) := by
  by_cases a : 3≤n
  · rw [show n=n-2+1+1 by omega,Col.run,Function.iterate_succ_apply,Function.iterate_succ_apply]
    exact (prepare (r.any.more e t d) (by omega : 0<n-2)).island _
  have g := r.long (by omega)
  refine ⟨?_,fun u => (a u).elim⟩
  rcases show n=1 ∨ n=2 by omega with rfl|rfl
  · rw [run_succ,run_zero]
    rw [abs_eq_max_neg] at e
    by_cases f : 0<k
    · exact .inl (g.up (by omega) d)
    exact .inr (g.down (by omega) t d)
  exact .inl ((regular (g.ready.good _) e rfl d le_rfl).two le_rfl |>.weaken (by omega))

theorem Island.ne (r : Island n v) : v.x≠0 := by
  obtain ⟨_,_,f,_⟩|⟨_,_,_,_,f,_⟩ := r.any <;>
    exact (f.x.peak (neg_ne_zero.mpr f.ne)).ne

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
