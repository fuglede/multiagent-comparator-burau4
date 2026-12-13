import Proofs.CompassDescentLocate

/-! Every reduced nonempty closed walk must exhibit a turn with the three displacement alternatives. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

open NormalizedReflectionFrame Flank
variable {b : Bool} {r p q : Parity.Letter} {u w : Walk}

theorem reflected_height (e : rho (foldFree (Y (u++p::w)))=1) (b : Bool) :
    height b (p::w)=height b (reverseSigns u) ∧
    height b w=height b (Parity.opposite p::reverseSigns u) := by
  constructor
  · rw [height,seen b e]; rfl
  rw [← reverse_snoc,height,seen b (u:=u++[p]) (v:=w) (by simpa using e)]
  rfl

theorem closed_start (e : rho (foldFree (Y (p::w)))=1) (b : Bool) :
    height b (p::w)+1=height b w := by
  obtain ⟨f,g⟩ := reflected_height (u:=[]) (p:=p) (w:=w) e b
  rw [f,g,show reverseSigns []=[] from rfl,first_rise]

theorem closed_located (e : rho (foldFree (Y (p::w)))=1)
    (red : FreeGroup.IsReduced (p::w)) : located (p::w) := by
  cases w with
  | nil =>
    have := closed_start e false
    rw [first_rise] at this
    omega
  | cons q w =>
    have a (b) := closed_start e b
    apply locate red
    · intro g; have := g false; have := a false; omega
    intro g
    obtain ⟨b,t⟩ := escape red g
    have := a b; omega

theorem kernel_located (a : Kernel w) (red : FreeGroup.IsReduced w) : located w := by
  cases w with
  | nil => exact (a.1 (map_one exchange)).elim
  | cons p w => exact closed_located (kernel_eq a) red

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
