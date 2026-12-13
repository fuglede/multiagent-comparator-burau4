import Proofs.CompassCrestFree

/-! Project the free group of levels onto the two generators of H. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def erase : FreeGroup ℤ →* F2 :=
  FreeGroup.lift fun j => if j=0 ∨ j=1 then generator j (-1) else 1

def Keeps (x u : F2) := ∃ g, schreier g=x ∧ erase g=u

variable {x y u v : F2}

theorem schreier_inj : Function.Injective schreier := by
  intro g h e
  have t : Y g.toWord = Y h.toWord := by
    rw [← schreier_word,← schreier_word,FreeGroup.mk_toWord,FreeGroup.mk_toWord,e]
  have z := plain_inj FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
    (exchange_injective t)
  simpa only [FreeGroup.mk_toWord] using congrArg FreeGroup.mk z

theorem Keeps.unique (a : Keeps x u) (b : Keeps x v) : u=v := by
  obtain ⟨g,e,rfl⟩ := a
  obtain ⟨h,f,rfl⟩ := b
  rw [schreier_inj (e.trans f.symm)]

theorem Keeps.one : Keeps 1 1 := ⟨1,map_one _,map_one _⟩

theorem Keeps.mul (a : Keeps x u) (b : Keeps y v) : Keeps (x*y) (u*v) := by
  obtain ⟨g,rfl,rfl⟩ := a
  obtain ⟨h,rfl,rfl⟩ := b
  exact ⟨g*h,map_mul _ _ _,map_mul _ _ _⟩

theorem Keeps.inv (a : Keeps x u) : Keeps x⁻¹ u⁻¹ := by
  obtain ⟨g,rfl,rfl⟩ := a
  exact ⟨g⁻¹,map_inv _ _,map_inv _ _⟩

theorem Keeps.vertex (h : x ∈ H) : Keeps x x := by
  obtain ⟨w,a,rfl⟩ := h
  induction w with
  | nil => exact Keeps.one
  | cons p w ih =>
    obtain ⟨i,d⟩ := p
    have e := (off_iff _).mp a i d (by simp)
    rw [out,ite_eq_left e] at a
    have t : Keeps (generator i (-1)) (generator i (-1)) := by
      exact ⟨FreeGroup.of i,FreeGroup.lift_apply_of,by simp [erase,e]⟩
    rw [Y_cons]
    cases d
    · have b := t.inv
      rw [gen_inv,neg_neg] at b
      exact b.mul (ih a)
    exact t.mul (ih a)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
