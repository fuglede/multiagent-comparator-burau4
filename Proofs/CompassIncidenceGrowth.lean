import Proofs.CompassIncidencePeaks

/-! When the second coordinate is strictly smaller, each forward crossing increases the peak by one. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


namespace Col

structure State (v : Col) (h : ℤ) : Prop where
  x : Peak v.x h
  y : Cap v.y (h-1)
  c : Peak v.c h

structure Regular (v : Col) (h : ℤ) : Prop extends State v h where
  exact_y : Peak v.y (h-1)

variable {v : Col} {h i k : ℤ}

theorem dominated (a : Cap v.y (h-1)) (b : Peak v.c h) :
    Peak v.step.x (h+1) ∧ Peak v.step.c (h+1) := by
  obtain ⟨p,q,r,s⟩ := ends_reflection
  have hp : Peak (-P) 1 := p.hi
  have hq : Peak (B 0) 1 := q.hi
  have hr : Peak (C' 0) 1 := r.hi
  have hs : Peak P 1 := s.hi
  rw [add_comm]
  exact ⟨(hq.mul b).after (hp.cap.mul a) (by omega),(hs.mul b).after (hr.cap.mul a) (by omega)⟩

theorem dominant (a : Peak v.y i) (b : Cap v.c h) (e : h < i) :
    Peak v.step.x (i+1) ∧ Peak v.step.c (i+1) := by
  obtain ⟨p,q,r,s⟩ := ends_reflection
  have hp : Peak (-P) 1 := p.hi
  have hq : Peak (B 0) 1 := q.hi
  have hr : Peak (C' 0) 1 := r.hi
  have hs : Peak P 1 := s.hi
  rw [add_comm]
  exact ⟨(hp.mul a).add (hq.cap.mul b) (by omega),(hr.mul a).add (hs.cap.mul b) (by omega)⟩

theorem State.next (a : State v h) : Regular v.step (h+1) := by
  obtain ⟨x,c⟩ := dominated a.y a.c
  have y : Peak v.step.y (h+1-1) := by rw [add_sub_cancel_right]; exact a.x
  exact ⟨⟨x,y.cap,c⟩,y⟩

theorem State.more (a : State v h) (n : ℕ) : State (run n v) (h+n) := by
  induction n with
  | zero => simpa [run_zero]
  | succ n ih =>
    rw [run_succ,Nat.cast_succ,← add_assoc]
    exact ih.next.toState

theorem State.regular (a : State v h) {n : ℕ} (hn : 0 < n) :
    Regular (run n v) (h+n) := by
  obtain _|n := n
  · omega
  · rw [run_succ,Nat.cast_succ,← add_assoc]
    exact (a.more n).next

theorem initial_one : State (step seed) 1 := by
  have e : Peak seed.y 0 := peak_one
  obtain ⟨x,c⟩ := dominant e (show Cap seed.c (-1) from cap_zero _) (by decide)
  exact ⟨x,cap_zero _,c⟩

theorem initial {n : ℕ} (hn : 0 < n) : State (run n seed) n := by
  obtain _|n := n
  · omega
  rw [run,Function.iterate_succ_apply,Nat.cast_succ,add_comm]
  exact initial_one.more n

theorem seed_cases {n : ℕ} (hn : 0 < n) :
    Peak (run n seed).y ((n:ℤ)-1) ∨ (run n seed).y = 0 := by
  obtain _|n := n
  · omega
  cases n with
  | zero => exact .inr rfl
  | succ n =>
    left
    rw [run_succ,Nat.cast_succ,add_sub_cancel_right]
    exact (initial (by omega : 0 < n+1)).x

end Col

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
