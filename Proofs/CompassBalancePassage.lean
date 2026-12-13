import Proofs.CompassBalanceView

/-! A test with arbitrary endpoint exponents and an unbounded number of interior turns. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

open Gate

/-- The state records the next level and the last oriented central exponent. -/
inductive Passage (d : Bool) : ℤ → ℤ → F2 → Prop
  | start (q : ℤ) {k : ℤ} (e : k≠0) :
      Passage d 1 q (axisGen^q*(generator (-1) k*1))
  | more {i r : ℤ} {x : F2} (tail : Passage d (-i) r x) (q k : ℤ)
      (t : Allowed (orient d (power i k)) (orient d (power i q-r))) :
      Passage d i (power i q) (axisGen^q*(generator (-i) k*x))

variable {i r k : ℤ} {d : Bool} {x : F2}

theorem Passage.level (p : Passage d i r x) : i=1 ∨ i= -1 := by
  induction p with
  | start => omega
  | more _ _ _ _ ih => omega

theorem Passage.control (p : Passage d i r x) :
    Control (chooseEnd d (delay r (before i x))) := by
  induction p with
  | @start q k e =>
    have t : power 1 q=q := rfl
    rw [← t,show axisGen^(power 1 q)=axisGen^q by rw [t],
      before_step (Or.inl rfl),before_start,change_end,seed_end]
    exact first_follow (by cases d <;> simp [power,orient,e]) _
  | @more i r x tail q k t ih =>
    rw [before_step (by have := tail.level; omega),change_end]
    have a := ih.follow t
    rw [delay_end,delay_add,show orient d (power i q-r)+orient d r=orient d (power i q) by
      unfold orient; split <;> omega] at a
    exact a

theorem final_step {v : Col} {h a : ℤ} (f : Face v h a) (n : k≠0) :
    (Col.step (change k v)).x≠0 := by
  rcases lt_or_gt_of_ne n with e|e
  · have g := Crest.lower (v:=change k v) ((f.x.shift k).cap.mono (by omega)) f.c f.ne
    exact (g.x.peak (neg_ne_zero.mpr g.ne)).ne
  have g := higher (v:=change k v) (f.x.shift k) f.c (neg_ne_zero.mpr f.ne) (by omega)
  exact (g.x.peak (neg_ne_zero.mpr g.ne)).ne

theorem finish_end {v : Col} {k : ℤ} (e : (Col.step (change k v)).x=0) (d : Bool) :
    (Col.step (change (orient d k) (chooseEnd d v))).x = 0 := by
  cases d
  · exact e
  have t : (Col.step (change k v)).dual.x=0 := by
    change invert ((Col.step (change k v)).x) = 0
    rw [e,map_zero]
  rw [dual_step,show (change k v).dual = change (-k) v.dual from dual_pivot true _ _] at t
  exact t

theorem finish_eq (k : ℤ) (x : F2) :
    (ofWord (generator 1 k*x)).swap = Col.step (change (-k) (before 1 x)) := by
  rw [generator,zpow_neg_one,zpow_one,mul_assoc _ crossGen,mul_assoc,Col.neg,flip_axis]
  simp [before,view]


theorem Passage.nonzero (p : Passage d 1 r x) (n : k≠0) :
    ¬ Gate.zero (generator 1 k*x) := by
  have t := p.control
  rw [delay_end] at t
  obtain ⟨h,a,f,_⟩ := t.bound
  have u : Face (chooseEnd d (before 1 x)) h a := ⟨f.x,f.c,f.ne⟩
  have s := final_step u (show orient d (-k)≠0 by unfold orient; split <;> omega)
  intro z
  have b : (Col.step (change (-k) (before 1 x))).x=0 := by
    rw [← finish_eq]
    exact z
  exact s (finish_end b d)
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
