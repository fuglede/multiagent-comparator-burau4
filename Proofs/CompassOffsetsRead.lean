import Proofs.CompassOffsetsScan

/-! Recover literal lists of levels and exponents, including an optional terminal translation. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Offsets
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {v w : List (ℤ × ℤ)} {i j k l : ℤ} {s : EndsAt}

theorem head (a : passes ((i,k)::w)) :
    Resolve.Balanced (frontCol i k (spell ((i,k)::w))) := by
  obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp a
  exact (result h).2.balanced (result h).1

theorem tail (a : passes ((i,k)::w)) : passes w ∧ Resolve.Candidate i (spell w) := by
  cases w with
  | nil => exact ⟨rfl,.inl (.inl rfl)⟩
  | cons p w =>
    obtain ⟨j,l⟩ := p
    obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp a
    obtain ⟨s,t,e,_⟩ := cons_iff.mp h
    have r : passes ((j,l)::w) := Option.isSome_iff_exists.mpr ⟨s,t⟩
    refine ⟨r,?_⟩
    by_cases z : |i-j|=1
    · exact .inr ⟨_,_,head r,z⟩
    rw [abs_eq_max_neg] at z
    exact .inl (.inr ⟨_,_,(head r).recognize,by rw [abs_eq_max_neg]; omega⟩)

theorem read (a : passes v) (b : passes w)
    (e : output (spell v)=output (spell w)) : v=w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons q w =>
      obtain ⟨j,l⟩ := q
      exact (Resolve.distinct (head b).recognize.1.1 e.symm).elim
  | cons p v ih =>
    obtain ⟨i,k⟩ := p
    cases w with
    | nil => exact (Resolve.distinct (head a).recognize.1.1 e).elim
    | cons q w =>
      obtain ⟨j,l⟩ := q
      obtain ⟨rfl,_⟩ := Resolve.identify (head b).recognize (head a).recognize.1 e
      rw [spell,spell] at e
      obtain ⟨rfl,u⟩ := (tail a).2.read (tail b).2 e
      rw [ih (tail a).1 (tail b).1 u]

theorem parsed_of_pass (a : passes w) : Parsed (spell w) := by
  induction w with
  | nil => exact .one
  | cons p w ih =>
    obtain ⟨i,k⟩ := p
    exact .cons (ih (tail a).1) (tail a).2 (head a).recognize

theorem unique {m n : ℤ} (a : passes v) (b : passes w)
    (e : rho (foldFree (spell v*crossGen^m))=rho (foldFree (spell w*crossGen^n))) :
    v=w ∧ m=n := by
  have t := output_equal e
  rw [output_end,output_end] at t
  exact ⟨read a b t,(terminal e ((parsed_of_pass a).decode (parsed_of_pass b))).2⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Offsets
