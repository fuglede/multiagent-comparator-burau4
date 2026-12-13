import Proofs.CompassBeaconDivide

/-! Two-term arithmetic at the monomial boundary. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

open Crest
variable {x y : F2} {f g : R} {a b i j h l m : ℤ}

theorem top_base : Top base 1 (-1) (-1) := by
  have t := (top_T 1).neg.add_lower (top_T 0) (by decide) (-1) (by decide)
  have w := t.add_lower (top_T (-1)).neg (by decide) 1 (by decide)
  rw [base,Sides.S,← add_assoc,add_comm 1,← T_zero]
  exact w

theorem leading_peak (e : Top f i a l) : Col.Peak f i :=
  (Mark.of_top e).peak e.nz

theorem leading_unique (r : Top f i a l) (s : Top f j b m) : l=m := by
  have w := (leading_peak r).unique (leading_peak s)
  subst j
  apply mul_left_cancel₀ r.nz
  rw [← r.second,s.second,← s.first,r.first]

theorem leading_add (r : Top f i a l) (s : Col.Cap g j) (u : j < i-1) :
    Top (f+g) i a l := by
  have t : Mark g j _ := ⟨s,rfl⟩
  refine ⟨fun n h => ?_,?_,?_,r.nz⟩
  · simp [r.above _ h,t.above n (by omega)]
  · simp [r.first,t.above i (by omega)]
  simp [r.second,t.above (i-1) u]

theorem leading_clear (r : Top (base*f) i a l) : Top f (i-1) (-a) (l+1) := by
  have t : Mark f (i-1) _ := ⟨(clear_base (leading_peak r)).cap,rfl⟩
  have h := r.first
  have q := r.second
  rw [coeff_mul_top top_base.above t.above _ (by omega),top_base.first,top_base.second,
    t.above (i-(1-1)) (by omega)] at h
  rw [coeff_mul_top top_base.above t.above _ (by omega),top_base.first,top_base.second,
    show i-1-(1-1)=i-1 by omega] at q
  exact ⟨t.above,by omega,by rw [neg_mul,mul_add]; omega,neg_ne_zero.mpr r.nz⟩

theorem Narrow.minor_top (w : Narrow x y a b) : Top (minor x y) 2 1 (-2) := by
  rw [minor,w.out,w.back,neg_mul_neg,← T_add,w.sum,T_zero,sub_eq_add_neg]
  exact leading_add (top_base.mul top_base)
    (show Col.Peak 1 0 from ends_one.hi).neg.cap (by decide)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
