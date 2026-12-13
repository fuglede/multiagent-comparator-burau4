import Proofs.CompassBalanceJet

/-! The refreshed entries have opposite coefficients at the first two positions. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

structure Double (v : Col) (h a b : ℤ) : Prop where
  x : Jet v.x h (-a) (-b)
  c : Jet v.c h a b

variable {v : Col} {h a b c d : ℤ}

theorem refresh (y : Jet v.y h a b) (z : Jet v.c h c d) :
    Double (Col.step v) (h+1) (a+c) (b+a+(d+c)) := by
  obtain ⟨p,q,r,s⟩ := reflection
  rw [add_comm h]
  constructor
  · have u := ((Jet.of_top p).mul y).add ((Jet.of_top q).mul z)
    simp only [neg_one_mul] at u
    rw [show -(a+c)= -a + -c by ring, show -(b+a+(d+c))= -b + -a + (-d + -c) by ring]
    exact u
  · have u := ((Jet.of_top r).mul y).add ((Jet.of_top s).mul z)
    simp only [one_mul] at u
    exact u

theorem Double.face (t : Double v h a b) (e : a≠0) : Face v h a :=
  ⟨t.x.mark,t.c.mark,e⟩

theorem Double.drop (t : Double v h 0 b) (e : b≠0) : Face v (h-1) b := by
  have x := t.x
  rw [neg_zero] at x
  exact ⟨x.drop,t.c.drop,e⟩

theorem lagging (y : Col.Cap v.y (h-2)) (z : Jet v.c h a b) :
    Double (Col.step v) (h+1) a (b+a) := by
  simpa only [zero_add] using refresh (under y) z

theorem ahead (y : Jet v.y h a b) (z : Col.Cap v.c (h-2)) :
    Double (Col.step v) (h+1) a (b+a) := by
  simpa only [add_zero] using refresh y (under z)

theorem close (y : Jet v.y h (-a) (-b)) (z : Jet v.c h c d) :
    Double (Col.step v) (h+1) (c-a) (d-b+(c-a)) := by
  rw [show c-a= -a+c by ring,show d-b+(-a+c)= -b + -a + (d+c) by ring]
  exact refresh y z

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
