import Proofs.CompassBalanceTrack

/-! A test using two optional integers and the current signed level. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

def readGaps : ℤ × Bool → Walk → Option (Offset × Offset)
  | _, [] => some (none,none)
  | (i,d), (j,b)::w =>
    match readGaps (j,b) w with
    | none => none
    | some (r,s) =>
      let f := Crest.flip (sign b) (sign d)
      let k := power (sign d) (i-j)
      if clear f k r && clear f (-k) s then some (next f k r,next f (-k) s) else none

def passed : Walk → Bool
  | [] => true
  | p::w => (readGaps p w).isSome

variable {i : ℤ} {d : Bool} {w : Walk} {r s : Offset}

theorem readGaps_sound (e : readGaps (i,d) w = some (r,s)) :
    Readable (Y ((i,d)::w)) ∧ Tracks (frontCol i (sign d) (Y ((i,d)::w))) r s := by
  have mag (a : Bool) : (sign a).natAbs=1 := by cases a <;> decide
  have sig (a : Bool) : sign a=if sign a<0 then -1 else 1 := by cases a <;> decide
  induction w generalizing i d r s with
  | nil =>
    simp [readGaps] at e
    obtain ⟨rfl,rfl⟩ := e
    rw [Y_cons,show Y []=1 from map_one exchange]
    have t : Tracks (frontCol i (sign d) (generator i (sign d)*1)) none none := by
      rw [mul_one,first_col,mag,run_succ,run_zero]
      exact tracks_start
    exact ⟨.cons .one t.1 (sig _),t⟩
  | cons p w ih =>
    obtain ⟨j,b⟩ := p
    rw [readGaps] at e
    cases t : readGaps (j,b) w with
    | none => simp [t] at e
    | some z =>
      obtain ⟨a,c⟩ := z
      simp only [t, Bool.and_eq_true] at e
      split at e
      next h =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
        obtain ⟨u,v⟩ := ih t
        have g := v.step h.1 h.2
        rw [Y_cons,more_col i j (sign d) (sign b),mag,run_succ,run_zero]
        exact ⟨.cons u (by rw [more_col i j (sign d) (sign b),mag,run_succ,run_zero]; exact g.1)
          (sig d),g⟩
      contradiction

theorem readable_of_passed (t : passed w) : Readable (Y w) := by
  cases w with
  | nil => rw [show Y []=1 from map_one exchange]; exact .one
  | cons p w =>
    obtain ⟨i,d⟩ := p
    rw [passed] at t
    obtain ⟨⟨r,s⟩,e⟩ := Option.isSome_iff_exists.mp t
    exact (readGaps_sound e).1

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
