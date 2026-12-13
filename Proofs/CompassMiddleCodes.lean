import Proofs.CompassMiddleTri

/-! Three binary choices suffice for all three eigenforms up to separate translations. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

open Gate
variable {x : F2} {f g : R}

theorem Translate.mul (t : Translate f g) (a : R) : Translate (a*f) (a*g) := by
  obtain ⟨i,rfl⟩ := t
  exact ⟨i,by rw [mul_left_comm]⟩

abbrev Code := Bool × Bool × Bool

def Tagged (x : F2) (c : Code) :=
  V x=1 ∧ Translate (observable x) (model 4 tile c.1) ∧
  Translate (Col.plus (tailCol x))
    (Resolve.weight * (if c.2.1 then model 3 tri c.2.2 else 1)) ∧
  Translate (Col.minus (tailCol x))
    (Resolve.weight * (if c.2.1 then 1 else model 3 tri c.2.2))

theorem tag (e : V x=1) (w : width (observable x)=4) : ∃ c, Tagged x c := by
  have v := based e
  obtain ⟨p,_,m,a,_,b,hp,_,hm⟩ := factors v
  obtain ⟨d,r⟩ := tiles w
  have s := tri_pair v a b r.norm
  rcases divide_energy hp hm s with ⟨u,t⟩|⟨t,u⟩
  · obtain ⟨l,h⟩ := tri_shapes t hm
    exact ⟨⟨d,false,l⟩,e,r,a.symm ▸ u.mul _,b.symm ▸ h.mul _⟩
  obtain ⟨l,h⟩ := tri_shapes t hp
  exact ⟨⟨d,true,l⟩,e,r,a.symm ▸ h.mul _,b.symm ▸ u.mul _⟩

def HasCode (x : F2) (c : Code) := ∃ j : ℤ, Tagged (crossGen^j*x) c

theorem encode (w : width (observable x)=4) : ∃ c, HasCode x c := by
  obtain ⟨j,e⟩ := centre x
  obtain ⟨c,h⟩ := tag e (by rw [observable_left,w])
  exact ⟨c,-j,h⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
