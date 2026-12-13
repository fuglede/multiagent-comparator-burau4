import Proofs.CompassOffsetsUpdate

/-! A right-to-left test on lists of levels and signed powers. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Offsets
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

def spell : List (ℤ × ℤ) → F2
  | [] => 1
  | (i,k)::w => generator i k*spell w

def accept (k : ℤ) (s : EndsAt) : Option EndsAt :=
  if k≠0 ∧ valid s then some s else none

def scan (i k : ℤ) : List (ℤ × ℤ) → Option EndsAt
  | [] => accept k (beginAt k.natAbs)
  | (j,l)::w => do
    let s ← scan j l w
    if i=j then none
    else accept k (advance s (Crest.flip l k) (power k (i-j)) k.natAbs)

def passes : List (ℤ × ℤ) → Bool
  | [] => true
  | (i,k)::w => (scan i k w).isSome

variable {v w : List (ℤ × ℤ)} {i j k l : ℤ} {s : EndsAt}

theorem accept_iff (k : ℤ) (t : EndsAt) : accept k t=some s ↔ k≠0 ∧ valid t ∧ t=s := by
  unfold accept
  split <;> simp_all

theorem cons_iff :
    scan i k ((j,l)::w)=some s ↔
    ∃ r, scan j l w=some r ∧ i≠j ∧ k≠0 ∧ valid s ∧
        advance r (Crest.flip l k) (power k (i-j)) k.natAbs=s := by
  rw [scan]
  cases h : scan j l w with
  | none => simp
  | some r =>
    by_cases e : i=j
    · simp [e]
    simp [e,accept_iff]
    grind

theorem result (h : scan i k w=some s) :
    valid s ∧ Correct s (frontCol i k (spell ((i,k)::w))) := by
  induction w generalizing i k s with
  | nil =>
    rw [scan,accept_iff] at h
    obtain ⟨_,u,rfl⟩ := h
    rw [spell,spell,mul_one,Balance.first_col]
    exact ⟨u,begin_correct _⟩
  | cons q w ih =>
    obtain ⟨j,l⟩ := q
    obtain ⟨r,t,e,_,u,rfl⟩ := cons_iff.mp h
    obtain ⟨g,b⟩ := ih t
    rw [spell,more_col i j k l]
    refine ⟨u,b.more g _ ?_ _⟩
    unfold power; split <;> omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Offsets
