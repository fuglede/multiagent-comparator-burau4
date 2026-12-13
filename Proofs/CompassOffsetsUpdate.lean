import Proofs.CompassOffsetsTwo

/-! An integer update for every shift with distinct neighboring levels. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Offsets
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {v w : Col} {p f m i j k l : ℤ} {d : Bool} {n : ℕ} {a : Profile}

def shift (a : Profile) (d : Bool) (k : ℤ) : Profile :=
  if k=1 then upOne d a
  else if k= -1 then downOne d a
  else if k= -2 ∧ d=true then ⟨2-a.rise,0⟩
  else if k=2 ∧ d=false then ⟨1,a.rise-1⟩
  else if k<0 then ⟨0,0⟩ else ⟨1,1⟩

theorem records.shift (h : records a v) (t : ready a) (d : Bool) (s : k≠0) :
    records (Offsets.shift a d k) (pivot d k v) := by
  unfold Offsets.shift
  split
  next e => subst k; exact h.up_one t d
  split
  next e => subst k; exact h.down_one t d
  split
  next e => obtain ⟨rfl,rfl⟩ := e; exact h.two_left t
  split
  next e => obtain ⟨rfl,rfl⟩ := e; exact h.two_right t
  split
  · apply h.leftward t (by omega)
    intro z; subst d; simp_all only [and_true]; omega
  apply h.rightward t (by omega)
  intro z; subst d; simp_all only [and_true]; omega

structure EndsAt where
  top : Profile
  bottom : Profile
  deriving DecidableEq, Repr

def valid (s : EndsAt) := ready s.top ∧ ready s.bottom
instance (s : EndsAt) : Decidable (valid s) := by unfold valid; infer_instance

def beginAt (n : ℕ) : EndsAt := ⟨seed n,seed n⟩

def advance (s : EndsAt) (d : Bool) (k : ℤ) (n : ℕ) : EndsAt :=
  ⟨grow n (shift s.top d k),grow n (shift s.bottom d (-k))⟩

structure Correct (s : EndsAt) (v : Col) : Prop where
  top : records s.top v
  bottom : records s.bottom v.dual
  orbit : Descent.Orbit v

theorem run_orbit (e : Descent.Orbit v) (n : ℕ) : Descent.Orbit (Col.run n v) := by
  induction n with
  | zero => rw [run_zero]; exact e
  | succ n ih => rw [run_succ]; exact ih.step

theorem begin_correct (n : ℕ) : Correct (beginAt n) (Col.run n Gate.origin) :=
  ⟨start _,by rw [dual_run]; exact start_dual _,run_orbit .initial _⟩

variable {s : EndsAt}

theorem Correct.balanced (e : Correct s v) (u : valid s) : Resolve.Balanced v :=
  ⟨e.top.strong u.1,e.bottom.strong u.2,norm_bound e.orbit⟩

theorem Correct.more (e : Correct s v) (u : valid s) (d : Bool) (h : k≠0) (n : ℕ) :
    Correct (advance s d k n) (Col.run n (pivot d k v)) := by
  refine ⟨(e.top.shift u.1 d h).run _,?_,run_orbit (e.orbit.move d k) n⟩
  rw [dual_run,dual_pivot]
  exact (e.bottom.shift u.2 d (neg_ne_zero.mpr h)).run _

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Offsets
