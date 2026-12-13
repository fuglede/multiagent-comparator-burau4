import Proofs.CompassCrestResidueStep

/-! Preservation under arbitrarily long runs and both signs of their exponents. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open Col

variable {v : Col} {m i j k : ℤ} {n : ℕ} {x : F2}

theorem Lane.more (l : Lane m v) (n : ℕ) : Lane m (Col.run n v) := by
  induction n with
  | zero => exact l
  | succ n ih =>
    rw [run_succ]
    exact ih.live.lane m

theorem Lane.start (m : ℤ) (hn : 0 < n) : Lane m (Col.run n Col.seed) := by
  obtain _|n := n
  · omega
  rw [Col.run,Function.iterate_succ_apply]
  exact (show Lane m (Col.step Col.seed) from ⟨_,_,first,.inl rfl⟩).more n

theorem Lane.initial (m : ℤ) (hi : 2 ≤ |i|) :
    Lane m (view i (crossGen^i)) := by
  rw [abs_eq_max_neg] at hi
  obtain ⟨n,h,rfl|rfl⟩ := signs (by omega : i≠0) (by omega)
  · rw [view,ite_eq_right (by omega : ¬(n:ℤ)+1<0),first_run]
    exact Lane.start _ h
  · rw [view,ite_eq_left (by omega : -(n:ℤ)<0),rev_run]
    exact Lane.start _ h

theorem Lane.advance (l : Lane m (view i x)) (hm : 3 ≤ m) (t : m ∣ k) (hk : k≠0)
    (hj : 2 ≤ |j|) (e : flip i j=true) :
    Lane m (view j (crossGen^j*(axisGen^k*x))) := by
  have ht : m ∣ power j k := by unfold power; split <;> simp [t]
  have hu : power j k ≠ 0 := by unfold power; split <;> simp [hk]
  rw [abs_eq_max_neg] at hj
  rw [read,e,show j.natAbs=j.natAbs-2+1+1 by omega,Col.run,
    Function.iterate_succ_apply,Function.iterate_succ_apply]
  exact (l.switch hm ht hu).more (j.natAbs-2)

theorem Lane.ne (l : Lane m (view i x)) : X x 2 0 ≠ 0 := by
  obtain ⟨_,_,f,_⟩ := l.live
  have t := (f.c.peak f.ne).ne
  unfold view at t
  split at t <;> exact t

theorem flip_neg (h : i ≠ 0) : flip i (-i) = true := by
  unfold flip
  by_cases e : i<0
  · simp [e]; omega
  simp [e]; omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
