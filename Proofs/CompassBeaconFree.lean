import Proofs.CompassBeaconWords

/-! Any two distinct images of conjugates of the peripheral commutator freely generate. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {r : Bool → F2} {x y : F2}

theorem Separated.injective (h : Separated r) :
    Function.Injective ((rho.comp foldFree).comp (word r)) := by
  apply (injective_iff_map_eq_one _).mpr
  intro w t
  change rho (foldFree (word r w))=1 at t
  have e : X (word r w)=1 := by rw [← X_one,rho_eq,map_one,map_one,t]
  have hr := FreeGroup.isReduced_toWord (x := w)
  rw [← FreeGroup.mk_toWord (x := w)] at e ⊢
  cases a : w.toWord with
  | nil => rfl
  | cons p tail =>
    rw [a] at hr e
    obtain ⟨d,s⟩ := p
    obtain ⟨k,u,v⟩ := h.head tail d s hr
    exact (v.detect (h d) (by intro z; simp [z] at u) e).elim

def pair (x y : F2) := word (fun d => if d then y else x)

theorem free_pair (h : X (square x)≠X (square y)) :
    Function.Injective ((rho.comp foldFree).comp (pair x y)) := by
  apply Separated.injective
  intro d
  cases d
  · exact h
  exact h.symm

theorem pair_a (x y : F2) : pair x y axisGen=square x := by simp [pair,word,axisGen]
theorem pair_b (x y : F2) : pair x y crossGen=square y := by simp [pair,word,crossGen]

theorem free_iff (x y : F2) :
    Function.Injective ((rho.comp foldFree).comp (pair x y)) ↔ X (square x)≠X (square y) := by
  refine ⟨fun h t => ?_, free_pair⟩
  have z : axisGen=crossGen := h (by
    simp only [MonoidHom.comp_apply,pair_a,pair_b,rho_eq.mp t])
  have := congrArg Middle.indexB z
  simp [Middle.indexB,Middle.countB,axisGen,crossGen] at this

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
