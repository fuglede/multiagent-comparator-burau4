import Proofs.CompassGapOrderJump

/-! The combined decoder identifies the terminal power and rules out matching arcs at every kernel cut. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.GapOrder
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise
noncomputable section

open NormalizedReflectionFrame Flank

variable {b : Bool} {v w : Walk} {m n : ℤ}

theorem acceptsWalk.end_unique (a : acceptsWalk b v) (c : acceptsWalk b w)
    (e : rho (foldFree (Y v*crossGen^m))=rho (foldFree (Y w*crossGen^n))) :
    v=w ∧ m=n := by
  have t := output_equal e
  rw [output_end,output_end] at t
  obtain rfl := a.unique c t
  rw [map_mul,map_mul,map_mul,map_mul,mul_right_inj] at e
  exact ⟨rfl,Gate.same_power (congrArg value (rho_eq.mpr e))⟩

theorem no_cut (h : Kernel (v++w)) (a : acceptsWalk b v)
    (c : acceptsWalk b (reverseSigns w)) : False := by
  have e := a.unique c (cut_output h)
  apply h.1
  rw [Y_append,e,Y_reverse,inv_mul_cancel]

theorem fails (h : Kernel (v++w)) (b : Bool) :
    check b v=false ∨ check b (reverseSigns w)=false := by
  by_cases a : check b v=true
  · exact .inr (Bool.eq_false_iff.mpr fun t => no_cut h (use_check a) (use_check t))
  exact .inl (Bool.eq_false_iff.mpr a)

theorem deficit (h : Kernel (v++w)) (hv : check b v=true)
    (hw : succeeds b (reverseSigns w)=true) :
    (reverseSigns w).length < Excess.gain b (reverseSigns w) := by
  by_contra! l
  exact no_cut h (use_check hv) (use_uniform (uniform_of_tight hw l))

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.GapOrder
