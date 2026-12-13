import Proofs.CompassParityOverlap

/-! One successful end recovers arbitrary signed words when their sign sequences are prescribed. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

open NormalizedReflectionFrame

variable {b : Bool} {v w : Walk} {p : Letter}

theorem succeeds_tail (a : succeeds b (p::w)=true) : succeeds b w=true := by
  cases w with
  | nil => rfl
  | cons q w =>
    obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp a
    obtain ⟨_,g,_⟩ := report_prev e
    exact Option.isSome_iff_exists.mpr ⟨_,g⟩

theorem succeeds_level (a : succeeds b (p::w)=true) : ∃ h, LevelAt (side b (point p w)) h := by
  obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp a
  exact ⟨_,same_level (report_sound e).1⟩

theorem signs_unique (a : succeeds b v=true) (c : succeeds b w=true)
    (s : v.map Prod.snd=w.map Prod.snd) (e : output (Y v)=output (Y w)) : v=w := by
  induction v generalizing w with
  | nil => simpa using s
  | cons p v ih =>
    cases w with
    | nil => simp at s
    | cons q w =>
      obtain ⟨i,d⟩ := p
      obtain ⟨j,f⟩ := q
      simp only [List.map_cons,List.cons.injEq] at s
      obtain ⟨rfl,s⟩ := s
      obtain ⟨_,h⟩ := succeeds_level a
      obtain ⟨_,l⟩ := succeeds_level c
      unfold point at h l
      have g : i=j := identify_level h l e
      subst j
      rw [Y_cons,Y_cons] at e
      exact congrArg ((i,d) :: ·) (ih (succeeds_tail a) (succeeds_tail c) s (output_cancel _ e))

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
