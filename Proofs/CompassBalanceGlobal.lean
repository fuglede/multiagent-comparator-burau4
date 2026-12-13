import Proofs.CompassBalanceQuotient
import Proofs.CubeFilter

/-! Restrictions on every Nielsen transform and conjugate of a hypothetical kernel word. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

open NormalizedReflectionFrame Flank Nielsen

structure Resistant (x : F2) : Prop where
  eligible : ThreeCover.Eligible x
  barriers : Barriers x
  cuts : NoQuotient x
  paths : ∀ m i k, 3≤m → ¬Traverses m i k x

theorem resistant {x : F2} (n : x≠1) (e : rho (foldFree x)=1) : Resistant x := by
  have t : X x=1 :=
    (rho_eq.mpr (e.trans (by rw [map_one,map_one]))).trans X_one
  refine ⟨ThreeCover.eligible_reword n e [], barriers (fun s => n (split_trivial s t)) ?_,
    no_quotient n e,fun _ _ _ a p => p.detect a e⟩
  simp [Gate.zero,t]

def AllBases (x : F2) :=
  ∀ (l : List Move) (g : F2), Resistant (g⁻¹*reword l x*g)

theorem all_bases {x : F2} (n : x≠1) (e : rho (foldFree x)=1) : AllBases x := by
  intro l g
  apply resistant
  · intro h
    apply ThreeCover.reword_ne_one l n
    calc
      reword l x = g*(g⁻¹*reword l x*g)*g⁻¹ := by group
      _ = 1 := by rw [h]; group
  simp only [map_mul,map_inv,(reword_ker l x).mpr e,mul_one,inv_mul_cancel]

structure FinalTest (w : Walk) : Prop where
  remaining : Gate.Remaining w
  bases : AllBases (Y (Gate.testWord w))

theorem unfaithful_iff_final :
    (∃ b : Braid, b≠1 ∧ rho b=1) ↔
      ∃ w, FinalTest w ∧ Gate.zero (Y (Gate.testWord w)) := by
  constructor
  · intro h
    obtain ⟨w,n,a⟩ := negative_minimum h
    have t : Minimum (Gate.testWord w) :=
      a.conjugate _ (Flank.translated (-1) (Flank.anchored w))
        (by simp [Gate.testWord,Flank.translate,Flank.anchored])
    have b := boundary n a.reduced (anchor_hit a)
    have e : rho (foldFree (Y (Gate.testWord w))) = 1 := by
      rw [rho_eq.mp (t.kernel.2.trans X_one.symm),map_one,map_one]
    refine ⟨w,⟨⟨b,Gate.survives a ?_⟩,all_bases t.kernel.1 e⟩,by simp [Gate.zero,t.kernel.2]⟩
    have := b.short
    rw [Flank.anchored,List.length_cons]; omega
  · rintro ⟨w,h,e⟩
    exact ⟨_,h.remaining.deep.witness e⟩

theorem faithful_iff_final :
    Function.Injective rho ↔ ∀ w, FinalTest w → ¬Gate.zero (Y (Gate.testWord w)) := by
  constructor
  · intro h w a
    exact Gate.faithful_iff_zero.mp h _ a.remaining.deep
  intro h
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro b hb
  by_contra hn
  obtain ⟨w,a,e⟩ := unfaithful_iff_final.mp ⟨b,hn,hb⟩
  exact h w a e

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
