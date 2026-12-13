import Proofs.CompassBalanceFree

/-! Conjugate squares at distance two freely generate. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

open NormalizedReflectionFrame

theorem two_reader {r u : Bool → ℤ} (e : |r true-r false|=2)
    (hu : ∀ d, 2 ∣ u d) (n : ∀ d, u d≠0) : Reader r u Control := by
  have t (d : Bool) : |r d-r (!d)|=2 := by
    cases d
    · rw [abs_sub_comm]; exact e
    exact e
  constructor
  · intro d
    exact Control.initial (t d)
  · intro d x k h hk a
    have q := t (!d)
    rw [Bool.not_not] at q
    apply a.advance _ q hk (dvd_trans (hu d) h)
    rw [show r (!d)-r d= -(r d-r (!d)) by ring]
    exact flip_neg (by have := t d; rw [abs_eq_max_neg] at this; omega)
  · exact fun _ _ f => f.ne
  · exact n

theorem conjugate_squares (i j : ℤ) (e : |j-i|=2) :
    Function.Injective ((rho.comp foldFree).comp
      (FreeGroup.lift fun d : Bool => generator (if d then j else i) 2)) :=
  (two_reader (r:=fun d => if d then j else i) (u:=fun _ => 2)
    e (fun _ => dvd_refl _) (by intro; decide)).injective

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
