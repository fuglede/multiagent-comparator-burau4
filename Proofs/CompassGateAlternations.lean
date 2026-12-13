import Proofs.CompassGatePeel

/-! The exceptional entry must cross at least three times in each direction on the central levels. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def Alternations (w : Walk) := ([1,-1,1,-1,1,-1] : List ℤ).Sublist (w.map Prod.fst)

theorem Failure.alternations {w : Walk} (f : Failure w) (g : Three w) : Alternations w := by
  obtain ⟨r,o,z⟩ := f
  by_contra h
  obtain ⟨u,w₁,f₁,h₁,g₁,r₁,a₁⟩ := peel_side (by decide) (.inl rfl) g r
    (show Avoid [1,-1,1,-1,1,-1] w from h)
  obtain ⟨x,w₂,f₂,h₂,g₂,r₂,a₂⟩ := peel_side (by decide) (.inr rfl) g₁ r₁ a₁
  obtain ⟨y,w₃,f₃,h₃,g₃,r₃,a₃⟩ := peel_side (by decide) (.inl rfl) g₂ r₂ a₂
  obtain ⟨s,w₄,f₄,h₄,g₄,r₄,a₄⟩ := peel_side (by decide) (.inr rfl) g₃ r₃ a₃
  obtain ⟨t,w₅,f₅,h₅,g₅,r₅,a₅⟩ := peel_side (by decide) (.inl rfl) g₄ r₄ a₄
  have h₆ := single_side (.inr rfl) g₅ r₅ a₅
  simp only [Side,ite_true,show (-1:ℤ)≠1 by decide,ite_false] at h₁ h₂ h₃ h₄ h₅ h₆
  have v := six h₁ h₂ h₃ h₄ h₅ h₆
  have a : zero (Y w) ↔ Split (Y w) := by
    rw [f₁,f₂,f₃,f₄,f₅]
    simpa only [mul_assoc] using v
  exact Bool.false_ne_true (o.symm.trans ((fits_iff _).mpr ((ordered_iff r).mpr (a.mp z))))

def Candidate (w : Walk) := Obstruction w ∧ (Three w → Alternations w)

theorem candidate {w : Walk} (h : Obstruction w) (e : zero (Y w)) : Candidate w :=
  ⟨h,Failure.alternations ⟨h.core.reduced,h.core.reject,e⟩⟩

theorem faithful_iff_candidate :
    Function.Injective rho ↔ ∀ w, Candidate w → ¬zero (Y w) := by
  rw [faithful_iff_obstruction]
  exact ⟨fun f w h => f w h.1,fun f w t e => f w (candidate t e) e⟩

theorem unfaithful_iff_candidate :
    (∃ b : Braid, b≠1 ∧ rho b=1) ↔ ∃ w, Candidate w ∧ zero (Y w) := by
  rw [unfaithful_iff_obstruction]
  constructor
  · rintro ⟨w,h,e⟩
    exact ⟨w,candidate h e,e⟩
  rintro ⟨w,h,e⟩
  exact ⟨w,h.1,e⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
