import Proofs.CompassBalanceResume

/-! The lengths on either side of each turn must sum to at least four. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

variable {v : Col} {m k : ℤ} {n p : ℕ} {d : Bool}

structure Permit (m : ℤ) (n : ℕ) (v : Col) : Prop where
  any : Good v m ∨ Isolated v m
  two : 2≤n → Good v m
  three : 3≤n → Ready v

theorem Ready.permit (r : Ready v) (m : ℤ) (n : ℕ) : Permit m n v :=
  ⟨.inl (r.good m),fun _ => r.good m,fun _ => r⟩

theorem regular (t : Good v m) (hm : 3≤m) (ek : |k|=m) (d : Bool) (hn : 2≤n) :
    Permit m n (Col.run n (pivot d k v)) := by
  have g : Good (Col.step (Col.step (pivot d k v))) m := by
    rw [abs_eq_max_neg] at ek
    by_cases h : 0 < k
    · exact (t.rise d (by omega : 2 ≤ k)).next m
    rw [← neg_neg k]
    cases d
    · exact (t.straight (by omega : 2 ≤ -k)).weaken (by omega)
    rw [show -k=m by omega]
    exact (t.switch hm).2 le_rfl
  by_cases e : n=2
  · subst n
    exact ⟨.inl g,fun _ => g,by omega⟩
  rw [show n=n-2+1+1 by omega,Col.run,Function.iterate_succ_apply,Function.iterate_succ_apply]
  exact (ready_after g.live (by omega : 0 < n-2)).permit m _

theorem Permit.step (t : Permit m p v) (hm : 3≤m) (ek : |k|=m) (d : Bool)
    (hn : 0<n) (s : 4 ≤ n+p) : Permit m n (Col.run n (pivot d k v)) := by
  by_cases u : n=1
  · subst n
    exact ⟨.inr ((t.three (by omega)).single hm ek d),by omega,by omega⟩
  by_cases w : 2≤p
  · exact regular (t.two w) hm ek d (by omega)
  rcases t.any with a|a
  · exact regular a hm ek d (by omega)
  exact (a.resume hm ek d (by omega)).permit m _

theorem Permit.nonzero (t : Permit m n v) : v.x≠0 := by
  obtain ⟨_,_,f,_⟩|⟨_,_,f,_⟩ := t.any <;>
    exact (f.x.peak (neg_ne_zero.mpr f.ne)).ne

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
