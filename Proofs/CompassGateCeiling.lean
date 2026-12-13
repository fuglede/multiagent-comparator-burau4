import Proofs.CompassGateSpan

/-! Universal degree bounds, including words on which the leading terms cancel. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open Col

structure Bound (v : Col) (h : ℤ) : Prop where
  x : Col.Cap v.x h
  y : Col.Cap v.y h
  c : Col.Cap v.c h

def Budget (v : Col) (h : ℤ) := ∃ i j, Bound v i ∧ Bound v.dual j ∧ i+j ≤ h+1

variable {v : Col} {h i j k : ℤ} {n : ℕ}

theorem bound_of_state (a : State v h) : Bound v h :=
  ⟨a.x.cap,a.y.mono (by omega),a.c.cap⟩

theorem Span.budget (a : Span v h) : Budget v h := by
  obtain ⟨_,_,u,w,r⟩ := a
  exact ⟨_,_,bound_of_state u,bound_of_state w,r.le⟩

theorem bound_step (x : Col.Cap v.x h) (y : Col.Cap v.y (h-1)) (c : Col.Cap v.c (h-1)) :
    Bound (Col.step v) h := by
  obtain ⟨p,q,r,s⟩ := ends_reflection
  have a : Col.Cap (-P) 1 := Col.Peak.cap p.hi
  have b : Col.Cap (B 0) 1 := Col.Peak.cap q.hi
  have d : Col.Cap (C' 0) 1 := Col.Peak.cap r.hi
  have e : Col.Cap P 1 := Col.Peak.cap s.hi
  exact ⟨(a.mul y).add (b.mul c) (by omega) (by omega),x,
    (d.mul y).add (e.mul c) (by omega) (by omega)⟩

theorem Bound.more (a : Bound v h) (n : ℕ) : Bound (Col.run n v) (h+n) := by
  induction n with
  | zero => simpa [run_zero]
  | succ n ih =>
    rw [run_succ,Nat.cast_succ,← add_assoc]
    exact bound_step (ih.x.mono (by omega)) (ih.y.mono (by omega)) (ih.c.mono (by omega))

theorem Budget.more (a : Budget v h) (n : ℕ) : Budget (Col.run n v) (h+2*n) := by
  obtain ⟨_,_,u,w,r⟩ := a
  exact ⟨_,_,u.more n,by rw [dual_run]; exact w.more n,by omega⟩

theorem Budget.width_le {x : F2} (a : Budget (look i x) h) (hh : 0 ≤ h) :
    width (X x 2 2) ≤ h := by
  by_cases e : X x 2 2=0
  · simpa [e,width,high]
  obtain ⟨_,_,u,w,r⟩ := a
  obtain ⟨j,l,b,_⟩ := finite_ends e
  have q : (look i x).c=X x 2 2 := by unfold look; split <;> rfl
  have s := u.c
  have t := w.c
  rw [q] at s
  rw [Col.dual,q] at t
  have := (show Col.Peak (X x 2 2) j from b.hi).le s
  have := ((show Col.Peak (invert (X x 2 2)) l from b.lo).shift 1).le t
  rw [(measure b).2.1]
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
