import Proofs.CompassBalancePowers

/-! A conjugate pair with arbitrary nonzero exponents of total magnitude at least four. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

open NormalizedReflectionFrame

theorem Distant.injective {r u : Bool → ℤ} {m : ℤ} (p : Distant m r u) :
    Function.Injective ((rho.comp foldFree).comp (liftPair r u)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro w hw
  change rho (foldFree (liftPair r u w)) = 1 at hw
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
    exact t.detect p.large hw

theorem distant_powers (i j k l : ℤ) (e : 3≤|j-i|)
    (h : k≠0) (t : l≠0) (s : 4≤|l|+|k|) :
    Function.Injective ((rho.comp foldFree).comp
      (FreeGroup.lift fun d : Bool => generator (if d then j else i) (if d then l else k))) :=
  (show Distant |j-i| (fun d => if d then j else i) (fun d => if d then l else k)
    from ⟨e,rfl,by intro d; cases d; exact h; exact t,s⟩).injective

theorem all_squares (i j : ℤ) (e : 2≤|j-i|) :
    Function.Injective ((rho.comp foldFree).comp
      (FreeGroup.lift fun d : Bool => generator (if d then j else i) 2)) := by
  rcases eq_or_lt_of_le e with h|h
  · exact conjugate_squares i j h.symm
  have p := distant_powers i j 2 2 h (by decide) (by decide) (by decide)
  simpa only [ite_self] using p

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
