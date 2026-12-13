import Proofs.CompassBalanceLocal

/-! Changing levels with a power at the central level between the crossings. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

def before (i : ℤ) (x : F2) := view i (crossGen^i*x)

theorem before_start : before (-1) 1=Col.step Col.seed := by
  rw [before,view,ite_eq_left (by decide),mul_one]
  exact rev_run 1

theorem before_step {i : ℤ} (e : i=1 ∨ i= -1) (q k : ℤ) (x : F2) :
    delay (power i q) (before i (axisGen^q*(generator (-i) k*x))) =
      twice (power i k) (delay (power i q) (before (-i) x)) := by
  rw [generator,neg_neg,mul_assoc (crossGen^i*axisGen^k),mul_assoc]
  unfold before
  have t : Crest.flip i i=false := by simp [Crest.flip]
  have s : Crest.flip (-i) i=true := by
    rcases e with rfl|rfl <;> decide
  rw [Crest.read i,Crest.read (-i),t,s,show i.natAbs=1 by omega,run_succ,run_zero,
    run_succ,run_zero]
  exact inserted _ _ _

def chooseEnd (d : Bool) (v : Col) := if d then v.dual else v
def orient (d : Bool) (k : ℤ) := if d then -k else k

theorem change_end (d : Bool) (i j : ℤ) (v : Col) :
    chooseEnd d (twice i (delay j v)) =
      twice (orient d i) (delay (orient d j) (chooseEnd d v)) := by
  cases d
  · rfl
  change (twice i (delay j v)).dual = twice (-i) (delay (-j) v.dual)
  rw [twice,twice,dual_step,dual_step]
  simp [Col.change,delay,Col.dual,add_comm]

theorem delay_end (d : Bool) (j : ℤ) (v : Col) :
    chooseEnd d (delay j v) = delay (orient d j) (chooseEnd d v) := by
  cases d <;> simp [chooseEnd,delay,orient,Col.dual]

theorem seed_end (d : Bool) : chooseEnd d (Col.step Col.seed) = Col.step Col.seed := by
  cases d
  · rfl
  change (Col.step Col.seed).dual=_
  rw [dual_step,show Col.seed.dual=Col.seed by simp [Col.dual,Col.seed]]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
