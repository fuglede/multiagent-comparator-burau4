import Proofs.CompassReturnCount

/-! Cost, parity, and a bound on the number of blocks of repeated signs. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch
noncomputable section

variable {d a m t n f : ℤ} {l : List Bool} {s i : Bool}

def turns : List Bool → ℤ
  | [] => 0
  | false::v => turns v
  | true::v => 1+turns v

theorem signs (l : List Bool) (x : ℤ) :
    twist l x=if turns l % 2=0 then x else -x := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih =>
    cases b
    · exact ih _
    rw [twist,turns,ih]; split_ifs <;> omega

theorem statistics (l : List Bool) :
    0≤turns l ∧ 0≤blocks i l ∧
    blocks i l ≤ turns l+(if i then 1 else 0) ∧
    turns l + blocks i l ≤ l.length ∧ cost l=2*l.length+turns l := by
  induction l generalizing i with
  | nil => cases i <;> simp [blocks,turns,cost]
  | cons b l ih =>
    have u := ih (i:=true)
    have v := ih (i:=false)
    cases i <;> cases b <;>
      simp only [blocks,turns,cost,List.length_cons,Nat.cast_succ,Bool.false_eq_true,↓reduceIte] at * <;>
      omega

theorem empty_blocks (z : blocks true l=0) : l=List.replicate l.length true ∧ cost l=3*l.length := by
  induction l with
  | nil => simp [cost]
  | cons b v ih =>
    cases b
    · have h := (statistics (i:=false) v).2.1
      simp only [blocks,↓reduceIte] at z; omega
    obtain ⟨e,g⟩ := ih z
    rw [List.length_cons,List.replicate_succ,cost]
    exact ⟨congrArg (true :: ·) e,by omega⟩


end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
