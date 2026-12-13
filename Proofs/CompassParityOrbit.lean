import Proofs.CompassParityPredict

/-! A linear scan that stops only when the predicted leading coefficient is zero. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

def changeDir (p q : Letter) := Crest.flip (sign q.2) (sign p.2)
def disp (p q : Letter) := power (sign p.2) (p.1-q.1)
def point (p : Letter) (w : Walk) := frontCol p.1 (sign p.2) (Y (p::w))

def along (b : Bool) (p q : Letter) (s : Pair) :=
  predict (changeDir p q) (orient b (disp p q)) s

def report (b : Bool) : Letter → Walk → Option Pair
  | _, [] => some (initial b)
  | p, q::w =>
    match report b q w with
    | none => none
    | some s => if (along b p q s).c.coeff=0 then none else some (along b p q s)

def succeeds (b : Bool) : Walk → Bool
  | [] => true
  | p::w => (report b p w).isSome

variable {b : Bool} {p q : Letter} {w : Walk} {s : Pair}

theorem point_start (p : Letter) : point p []=Col.step Gate.origin := by
  obtain ⟨i,d⟩ := p
  have mag : (sign d).natAbs=1 := by cases d <;> decide
  change frontCol i (sign d) (Y ((i,d)::[])) = _
  rw [Y_cons,show Y []=1 from map_one exchange,mul_one,Balance.first_col,mag,run_succ,run_zero]

theorem point_move (p q : Letter) (w : Walk) :
    point p (q::w) = Col.step (pivot (changeDir p q) (disp p q) (point q w)) := by
  obtain ⟨i,d⟩ := p
  obtain ⟨j,r⟩ := q
  have mag : (sign d).natAbs=1 := by cases d <;> decide
  change frontCol i (sign d) (Y ((i,d)::(j,r)::w)) = _
  rw [Y_cons,more_col i j (sign d) (sign r),mag,run_succ,run_zero]
  rfl

theorem report_prev (e : report b p (q::w)=some s) :
    ∃ r, report b q w=some r ∧ (along b p q r).c.coeff≠0 ∧ s=along b p q r := by
  rw [report] at e
  cases h : report b q w with
  | none => simp [h] at e
  | some r =>
    rw [h] at e
    simp at e
    exact ⟨r,rfl,e.1,e.2.symm⟩

theorem report_sound (e : report b p w=some s) : s.valid (side b (point p w)) := by
  induction w generalizing s p with
  | nil =>
    rw [point_start]
    simp [report] at e
    rw [← e]
    exact initial_sound b
  | cons q w ih =>
    obtain ⟨r,t,n,rfl⟩ := report_prev e
    rw [point_move,side_move]
    exact predict_sound (ih t) n

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
