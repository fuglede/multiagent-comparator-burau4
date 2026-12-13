import Proofs.CompassIncidenceGrowth

/-! Strict degree inequalities at switches of orientation. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


namespace Col

variable {v : Col} {h k : ℤ}

theorem up (a : State v h) (hk : 2 ≤ k) :
    State (step (change k v)) (k+h+1) := by
  obtain ⟨x,c⟩ := dominant (v := change k v) (a.x.shift k) a.c.cap (by omega)
  exact ⟨x,(a.y.shift (-k)).mono (by omega),c⟩

theorem down (a : State v h) (hk : 2 ≤ k) :
    Peak (step (change (-k) v)).x (h+1) ∧ Peak (step (change (-k) v)).c (h+1) :=
  dominated ((a.x.shift (-k)).cap.mono (by omega)) a.c

theorem down_two (a : State v h) (hk : 3 ≤ k)
    (hy : Peak v.y (h-1) ∨ v.y = 0) : ∃ i, State (step (step (change (-k) v))) i := by
  obtain ⟨x,c⟩ := down a (by omega : 2 ≤ k)
  rcases hy with hy|hy
  · have e : Peak (step (change (-k) v)).y (k+(h-1)) := by
      change Peak (T (- -k)*v.y) _
      rw [neg_neg]; exact hy.shift k
    obtain ⟨u,w⟩ := dominant e c.cap (by omega)
    exact ⟨_,u,x.cap.mono (by omega),w⟩
  · have e : State (step (change (-k) v)) (h+1) :=
      ⟨x,by simp [step,change,hy]; exact cap_zero _,c⟩
    exact ⟨_,e.next.toState⟩

theorem up_stage {n : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    ∃ i, Regular (stage n k) i := by
  rw [stage,run,Function.iterate_succ_apply]
  exact ⟨_,(up (initial hn) hk).regular (show 0 < 2*n by omega)⟩

theorem down_stage {n : ℕ} (hn : 0 < n) (hk : 3 ≤ k) :
    ∃ i, Regular (stage n (-k)) i := by
  obtain ⟨i,e⟩ := down_two (initial hn) hk (seed_cases hn)
  rw [stage,show 2*n+1 = (2*n-1)+1+1 by omega,run,Function.iterate_succ_apply,
    Function.iterate_succ_apply]
  exact ⟨_,e.regular (show 0 < 2*n-1 by omega)⟩

theorem up_finish {n : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    ∃ h, Peak (finish n k).c h ∧ Cap (finish n k).y (h-1) := by
  obtain ⟨i,e⟩ := up_stage hn hk
  have a : ∃ h, State (finish n k) h := by
    rw [finish,show n = n-1+1 by omega] -- restore the stage parameter after peeling one step
    rw [run,Function.iterate_succ_apply,Nat.sub_add_cancel hn]
    exact ⟨_,(up e.toState hk).more (n-1)⟩
  obtain ⟨h,s⟩ := a
  exact ⟨_,s.c,s.y⟩

theorem down_finish {n : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    ∃ h, Peak (finish n (-k)).c h ∧ Cap (finish n (-k)).y (h-1) := by
  obtain ⟨i,e⟩ := down_stage (by omega : 0 < n) hk
  obtain ⟨j,b⟩ := down_two e.toState hk (.inl e.exact_y)
  have he : finish n (-k) = run (n-2) (step (step (change (-k) (stage n (-k))))) := by
    unfold finish run
    conv_lhs => arg 2; rw [show n = n-2+1+1 by omega]
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
  rw [he]
  have s := b.more (n-2)
  exact ⟨_,s.c,s.y⟩

end Col

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
