import Proofs.CompassSpacingScan

/-! A test using one stored displacement certifies uniqueness among all strictly rising walks. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Spacing
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

open NormalizedReflectionFrame Flank
variable {b : Bool} {v w : Walk} {p q : Parity.Letter} {m n : ℤ}

theorem unique (g : accepts b v=true) (c : succeeds b w=true)
    (e : output (Y v)=output (Y w)) : v=w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons q w => exact ((above_empty c).ne (same_height e _)).elim
  | cons p v ih =>
    obtain ⟨r,h⟩ := Option.isSome_iff_exists.mp g
    obtain ⟨f,t⟩ := valid h
    cases w with
    | nil => exact ((above_empty t.success).ne (same_height e.symm _)).elim
    | cons q w =>
      obtain ⟨s,a⟩ := f.safe
      have m := a.head t.success c e
      subst q
      obtain ⟨i,d⟩ := p
      rw [Y_cons,Y_cons] at e
      exact congrArg ((i,d) :: ·) (ih (tail g) (succeeds_tail c) (output_cancel _ e))

theorem end_unique (g : accepts b v=true) (c : succeeds b w=true)
    (e : rho (foldFree (Y v*crossGen^m))=rho (foldFree (Y w*crossGen^n))) :
    v=w ∧ m=n := by
  have t := output_equal e
  rw [output_end,output_end] at t
  obtain rfl := unique g c t
  rw [map_mul,map_mul,map_mul,map_mul,mul_right_inj] at e
  exact ⟨rfl,Gate.same_power (congrArg value (rho_eq.mpr e))⟩

theorem no_cut (h : Kernel (v++w)) (g : accepts b v=true)
    (a : succeeds b (reverseSigns w)=true) : False := by
  have e := unique g a (cut_output h)
  apply h.1
  rw [Y_append,e,Y_reverse,inv_mul_cancel]

theorem constant (i : ℤ)
    (a : ∀ u p q r, w=u++p::q::r →
      Parity.orient b (disp p q)=(if changeDir p q then -1 else i)) :
    accepts b w=true := by
  cases w with
  | nil => rfl
  | cons q w =>
    suffices z : scan b q w=some none ∨ scan b q w=some (some i) by
      rcases z with z|z <;> simp [accepts,z]
    induction w generalizing q with
    | nil => exact .inl rfl
    | cons p w ih =>
      have t := ih (q:=p) (fun u x y r e => a (q::u) x y r (congrArg (q :: ·) e))
      rw [scan,a [] q p w rfl]
      rcases t with t|t <;> cases d : changeDir q p <;> simp [t,next]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Spacing
