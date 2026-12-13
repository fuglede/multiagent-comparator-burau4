import Proofs.CompassCrestMark

/-! The two refreshed entries always have opposite leading coefficients. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open Col

structure Face (v : Col) (h a : ℤ) : Prop where
  x : Mark v.x h (-a)
  c : Mark v.c h a
  ne : a ≠ 0

variable {v : Col} {h i a b : ℤ}

theorem face (y : Mark v.y h b) (c : Mark v.c h a) (e : a+b ≠ 0) :
    Face (Col.step v) (h+1) (a+b) := by
  obtain ⟨p,q,r,s⟩ := reflection
  rw [add_comm h]
  refine ⟨?_,?_,e⟩
  · have u := ((Mark.of_top p).mul y).add ((Mark.of_top q).mul c)
    simpa only [Col.step,Col.pair,mirror,neg_one_mul,neg_add_rev] using u
  · have u := ((Mark.of_top r).mul y).add ((Mark.of_top s).mul c)
    simpa only [Col.step,Col.pair,mirror,one_mul,add_comm b a] using u

theorem lower (y : Col.Cap v.y (h-1)) (c : Mark v.c h a) (e : a≠0) :
    Face (Col.step v) (h+1) a := by
  have t : Mark v.y (h-1) (v.y.coeff (h-1)) := ⟨y,rfl⟩
  simpa only [add_zero] using face (t.pad (by omega : h-1<h)) c (by simpa using e)

theorem higher (y : Mark v.y i b) (c : Mark v.c h a) (e : b≠0) (t : h < i) :
    Face (Col.step v) (i+1) b := by
  simpa only [zero_add] using face y (c.pad t) (by simpa using e)

theorem Face.state (f : Face v h a) (y : Col.Cap v.y (h-1)) : State v h :=
  ⟨f.x.peak (neg_ne_zero.mpr f.ne),y,f.c.peak f.ne⟩

theorem Face.next (f : Face v h a) (y : Col.Cap v.y (h-1)) :
    Face (Col.step v) (h+1) a := lower y f.c f.ne

theorem first : Face (Col.step Col.seed) 1 1 :=
  higher (v := Col.seed) mark_one (mark_zero (-1)) (by decide) (by decide)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
