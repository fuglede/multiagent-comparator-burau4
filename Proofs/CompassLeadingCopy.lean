import Proofs.CompassLeadingPair

/-! The inactive coordinate carries the pair from just before the most recent equal-sign transition. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent
noncomputable section

def saved (b : Bool) : Parity.Letter → Walk → Option (ℤ × ℤ)
  | _, [] => none
  | p, q::w => if p.2=q.2 then some (topPair b (q::w)) else saved b q w

def records (f : R) : Option (ℤ × ℤ) → Prop
  | none => f=0
  | some a => stored f a

def other (b : Bool) (p : Parity.Letter) (w : Walk) := (Parity.side b (point p w)).y

variable {b : Bool} {v w : Walk} {p q : Parity.Letter}
variable {f : R} {s : Option (ℤ × ℤ)} {a : ℤ × ℤ}

theorem records.shift (t : records f s) (k : ℤ) : records (T k*f) s := by
  cases s with
  | none => change f=0 at t; simp [records,t]
  | some d => exact stored.shift t k

theorem records.forced (t : records f s) (r : stored f a) : s=some a := by
  cases s with
  | none => exact (r.nonzero t).elim
  | some d => exact congrArg some (stored.unique t r)

theorem copy_pair (a : succeeds b (p::w)=true) :
    records (other b p w) (saved b p w) := by
  induction w generalizing p with
  | nil =>
    rw [other,point_start,saved,records]
    cases b <;> simp [Parity.side,Col.dual,Col.step,Gate.origin]
  | cons q w ih =>
    have t := succeeds_tail a
    rw [other,point_move,side_move,saved]
    split
    next s =>
      rw [show changeDir p q=false by simp [changeDir,s,Crest.flip]]
      exact (strict_save (rises t)).shift (-Parity.orient b (disp p q))
    next s =>
      have d : changeDir p q=true := by
        cases u : p.2 <;> cases z : q.2 <;> simp [changeDir,u,z,sign,Crest.flip] at s ⊢
      rw [d]
      exact (ih t).shift (-Parity.orient b (disp p q))

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading
