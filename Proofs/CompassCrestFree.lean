import Proofs.CompassCrestLetters

/-! Injectivity on two conjugate powers at distance at least two. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open NormalizedReflectionFrame

variable {m : ℤ} {r u : Bool → ℤ}

theorem PairData.detect (a : PairData m r u) {w : F2} (hw : w≠1) :
    ∃ d : Bool, X (framed (r d) (r d) (liftPair r u w)) 2 0 ≠ 0 := by
  have hr := FreeGroup.isReduced_toWord (x := w)
  rw [← FreeGroup.mk_toWord (x := w)]
  cases he : w.toWord with
  | nil => exact False.elim (hw (FreeGroup.toWord_eq_nil_iff.mp he))
  | cons p tail =>
    rw [he] at hr
    obtain ⟨d,s⟩ := p
    obtain ⟨n,f⟩ := a.head tail d s hr
    obtain ⟨ht,hn⟩ := a.power d s n
    have e := a.space' d
    rw [abs_sub_comm] at e
    obtain ⟨q,hq,b⟩ := f.detect a.large ht hn e
    rcases hq with rfl|rfl
    · exact ⟨d,b⟩
    · exact ⟨!d,b⟩

theorem PairData.injective (a : PairData m r u) :
    Function.Injective ((rho.comp foldFree).comp (liftPair r u)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro w hw
  change rho (foldFree (liftPair r u w)) = 1 at hw
  change w = 1
  by_contra hn
  obtain ⟨d,e⟩ := a.detect hn
  exact e (frame_kernel hw _)

/-- The matrices of the two indicated conjugates freely generate. -/
theorem conjugates_injective (i j m : ℤ) (hd : 2 ≤ |j-i|) (hm : 3 ≤ m) :
    Function.Injective ((rho.comp foldFree).comp
      (FreeGroup.lift fun d : Bool => generator (if d then j else i) m)) :=
  (show PairData m (fun d => if d then j else i) (fun _ => m) from
    ⟨hm,hd,fun _ => dvd_refl _,fun _ => by omega⟩).injective

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
