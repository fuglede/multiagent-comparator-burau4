import Proofs.CompassMiddleAxis

/-! Factor out the three reference eigenforms and specialize at one. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

open Gate
variable {v : Col} {x : F2}

structure Based (v : Col) : Prop where
  orbit : Descent.Orbit v
  fst : mom 0 v.x=0
  snd : mom 0 v.y=0
  last : mom 0 v.c=1

theorem based (e : V x=1) : Based (tailCol x) := by
  refine ⟨tail_orbit x,?_,?_,?_⟩
  · exact congrArg (fun A : Mat => A 0 2) e
  · exact congrArg (fun A : Mat => A 1 2) e
  exact congrArg (fun A : Mat => A 2 2) e

theorem factors (h : Based v) :
    ∃ p f m : R, Col.plus v=Resolve.weight*p ∧ Col.flat v=Modes.slope*f ∧ Col.minus v=Resolve.weight*m ∧
      mom 0 p=1 ∧ mom 0 f=1 ∧ mom 0 m=1 := by
  have b : B 0 = -Resolve.weight * Modes.slope := by
    simp only [B,T_zero,one_mul,Sides.S,Resolve.weight,Modes.slope,neg_add]
  have z : Resolve.weight ∣ B 0 := by rw [b,neg_mul,← mul_neg]; exact dvd_mul_right _ _
  have s : Modes.slope ∣ B 0 := by rw [b]; exact dvd_mul_left _ _
  have a : Resolve.weight ∣ Col.plus v := dvd_add
    (dvd_add (z.trans h.orbit.left) (dvd_mul_of_dvd_right (z.trans h.orbit.right) _))
    (dvd_mul_right _ _)
  have c : Resolve.weight ∣ Col.minus v := dvd_add
    (dvd_add (z.trans h.orbit.left) (dvd_mul_of_dvd_right (z.trans h.orbit.right) _))
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have d : Modes.slope ∣ Col.flat v := dvd_add
    (dvd_add (s.trans h.orbit.left) (s.trans h.orbit.right)) (dvd_mul_right _ _)
  obtain ⟨p,hp⟩ := a
  obtain ⟨m,hm⟩ := c
  obtain ⟨f,hf⟩ := d
  refine ⟨p,f,m,hp,hf,hm,?_⟩
  have r := congrArg (mom 0) hp
  have t := congrArg (mom 0) hf
  have w := congrArg (mom 0) hm
  norm_num [Col.plus,Col.flat,Col.minus,Resolve.weight,Modes.slope,map_add,
    (moments_mul _ _).1,mom_t,m_zero,h.fst,h.snd,h.last] at r t w
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
