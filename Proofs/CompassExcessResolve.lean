import Proofs.CompassExcessBound

/-! An ambiguous leading pair can still force the sign when the remaining degree is too small. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Excess
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading
noncomputable section

variable {b d : Bool} {v w : Walk} {p q : Parity.Letter}

def cheap (b : Bool) (w : Walk) := ∃ d, excess b d w<2

def clear (b : Bool) (w : Walk) :=
  succeeds b w=true ∧ ∀ u p v, w=u++p::v →
    saved b p v=some (topPair b (p::v)) → cheap b (p::v)

theorem cheap.tail (u : cheap b (p::v)) (a : succeeds b (p::v)=true) : cheap b v := by
  obtain ⟨d,l⟩ := u
  exact ⟨d,lt_of_le_of_lt (suffix_bound a d) l⟩

theorem cheap.clear (u : cheap b w) (a : succeeds b w=true) : clear b w := by
  refine ⟨a,?_⟩
  rintro r p v rfl _
  induction r with
  | nil => exact u
  | cons q r ih => exact ih (u.tail a) (succeeds_tail a)

theorem clear.tail (u : clear b (p::v)) : clear b v :=
  ⟨succeeds_tail u.1,fun r q w e => u.2 (p::r) q w (congrArg (p :: ·) e)⟩

theorem clear.head (u : clear b (p::v)) (a : succeeds b (q::w)=true)
    (e : output (Y (p::v))=output (Y (q::w))) : p=q := by
  by_contra n
  obtain ⟨d,f⟩ := u.2 [] p v rfl (alternative u.1 (rises a) e n)
  have g : excess b d (q::w)<2 := by rw [← same_excess e]; exact f
  exact n (same_sign_level (rises u.1).le (rises a).le
    ((forced u.1 f).trans (forced a g).symm) e)

theorem clear.unique (u : clear b v) (a : succeeds b w=true)
    (e : output (Y v)=output (Y w)) : v=w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons q w => exact ((above_empty a).ne (same_height e _)).elim
  | cons p v ih =>
    cases w with
    | nil => exact ((above_empty u.1).ne (same_height e.symm _)).elim
    | cons q w =>
      have t := u.head a e
      subst q
      obtain ⟨i,d⟩ := p
      rw [Y_cons,Y_cons] at e
      exact congrArg ((i,d) :: ·) (ih u.tail (succeeds_tail a) (output_cancel _ e))

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Excess
