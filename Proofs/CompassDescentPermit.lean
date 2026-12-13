import Proofs.CompassDescentRival

/-! Two modes of reconstruction with a designated end allowed to fall. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

def Dip (b strict : Bool) (p : Parity.Letter) (w : Walk) :=
  ∃ q v, w=q::v ∧ holds q v ∧
    height b (p::q::v)<height b (q::v) ∧ ¬still b q v ∧
    (strict=false → ¬triple b p q v)

def Permit (b strict : Bool) (p : Parity.Letter) (w : Walk) :=
  (holds p w ∧ (strict=true → height (!b) w<height (!b) (p::w))) ∨ Dip b strict p w

def Recover (b strict : Bool) (w : Walk) :=
  FreeGroup.IsReduced w ∧ ∀ u p v, w=u++p::v → Permit b strict p v

variable {b strict : Bool} {r p : Parity.Letter} {v w : Walk}

theorem Dip.rises (a : Dip b strict p v) (d : FreeGroup.IsReduced (p::v)) :
    height (!b) v<height (!b) (p::v) := by
  obtain ⟨q,v,rfl,u,l,_⟩ := a
  rw [(transfer d u l).2]; omega

theorem Dip.head (a : Dip b strict p v) (d : FreeGroup.IsReduced (p::v))
    (g : Permit b strict r w) (t : FreeGroup.IsReduced (r::w))
    (e : output (Y (p::v))=output (Y (r::w))) : p=r := by
  obtain ⟨q,v,rfl,u,l,h,j⟩ := a
  by_contra n
  apply h
  apply rival_rise d u l _ e n
  rcases g with ⟨f,x⟩|g
  · have s : strict=true := by
      cases strict
      · exact (j rfl (rival_held d u l f e)).elim
      rfl
    exact x s
  exact g.rises t

theorem Permit.head (a : Permit b strict p v) (d : FreeGroup.IsReduced (p::v))
    (g : Permit b strict r w) (t : FreeGroup.IsReduced (r::w))
    (e : output (Y (p::v))=output (Y (r::w))) : p=r := by
  rcases a with ⟨f,x⟩|l
  · rcases g with ⟨u,_⟩|y
    · exact head_eq f u e
    exact (y.head t (.inl ⟨f,x⟩) d e.symm).symm
  exact l.head d g t e

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
