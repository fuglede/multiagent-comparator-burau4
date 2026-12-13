import Proofs.CompassDescentPermit

/-! Recovery of signed letters from one column even with isolated degrees lost at a specified end. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

open NormalizedReflectionFrame

variable {b strict : Bool} {r p : Parity.Letter} {v w : Walk}

theorem Recover.tail (a : Recover b strict (p::v)) : Recover b strict v := by
  refine ⟨?_,fun u q w t => a.2 (p::u) q w (congrArg (p :: ·) t)⟩
  cases v with
  | nil => simp
  | cons q v => exact (FreeGroup.isReduced_cons_cons.mp a.1).2

theorem Recover.gain (a : Recover b strict (p::v)) :
    height (!b) [] < height (!b) (p::v) := by
  induction v generalizing p with
  | nil => rw [first_rise]; omega
  | cons q v ih =>
    apply lt_of_lt_of_le (ih a.tail)
    rcases a.2 [] p _ rfl with ⟨f,_⟩|g
    · exact f _
    exact (g.rises a.1).le

theorem Recover.nonempty (a : Recover b strict (p::v)) :
    output (Y (p::v))≠output (Y []) := fun e => a.gain.ne (same_height e.symm _)

theorem Recover.unique (a : Recover b strict v) (c : Recover b strict w)
    (e : output (Y v)=output (Y w)) : v=w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons q w => exact (c.nonempty e.symm).elim
  | cons p v ih =>
    cases w with
    | nil => exact (a.nonempty e).elim
    | cons q w =>
      have f := (a.2 [] p v rfl).head a.1 (c.2 [] q w rfl) c.1 e
      subst q
      obtain ⟨i,d⟩ := p
      rw [Y_cons,Y_cons] at e
      exact congrArg ((i,d) :: ·) (ih a.tail c.tail (output_cancel _ e))

theorem Recover.end_unique {m n : ℤ} (a : Recover b strict v) (c : Recover b strict w)
    (e : rho (foldFree (Y v*crossGen^m))=rho (foldFree (Y w*crossGen^n))) :
    v=w ∧ m=n := by
  have t := output_equal e
  rw [output_end,output_end] at t
  obtain rfl := a.unique c t
  rw [map_mul,map_mul,map_mul,map_mul,mul_right_inj] at e
  exact ⟨rfl,Gate.same_power (congrArg value (rho_eq.mpr e))⟩

theorem Growing.recover (a : Growing w) (b : Bool) : Recover b false w :=
  ⟨(ascent_iff.mpr a).reduced,fun u p v e =>
    .inl ⟨ascent_iff.mpr a u p v e,fun h => by contradiction⟩⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
