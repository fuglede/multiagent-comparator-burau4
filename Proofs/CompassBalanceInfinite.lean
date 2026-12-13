import Proofs.CompassBalanceCollect

/-! A free family containing the original first generator and both tails of conjugate cubes. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

open NormalizedReflectionFrame

theorem Family.injective {α : Type} {r u : α → ℤ} (p : Family r u) :
    Function.Injective ((rho.comp foldFree).comp (familyMap r u)) := by
  classical
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro w hw
  change rho (foldFree (familyMap r u w)) = 1 at hw
  change w = 1
  by_contra hn
  have hr := FreeGroup.isReduced_toWord (x := w)
  rw [← FreeGroup.mk_toWord (x := w)] at hw
  cases h : w.toWord with
  | nil => exact hn (FreeGroup.toWord_eq_nil_iff.mp h)
  | cons q tail =>
    rw [h] at hr hw
    obtain ⟨d,s⟩ := q
    obtain ⟨n,t⟩ := p.collect tail d s hr
    exact t.detect hw

theorem conjugate_family (i : ℤ) :
    Function.Injective ((rho.comp foldFree).comp
      (FreeGroup.lift fun j : ℤ => generator (i+3*j) (if j=0 then 1 else 3))) := by
  apply Family.injective (r:=fun j : ℤ => i+3*j) (u:=fun j => if j=0 then 1 else 3)
  constructor
  · intro j k; dsimp; omega
  · intro j k; omega
  · intro j; dsimp; split <;> decide
  intro j k n; split_ifs <;> first | decide | omega

theorem infinite_free :
    Function.Injective ((rho.comp foldFree).comp
      (FreeGroup.lift fun j : ℤ =>
        if j=0 then axisGen else crossGen^(-(3*j))*axisGen^3*crossGen^(3*j))) := by
  have e : (fun j : ℤ => generator (0+3*j) (if j=0 then 1 else 3)) =
      (fun j : ℤ => if j=0 then axisGen else crossGen^(-(3*j))*axisGen^3*crossGen^(3*j)) := by
    funext j
    by_cases h : j=0 <;> simp [h,generator]
  have t := conjugate_family 0
  rwa [e] at t

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
