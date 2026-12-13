import Proofs.CompassParityEven

/-! Every conjugate in every Nielsen basis must pass both cyclic counts. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

open Flank Nielsen NormalizedReflectionFrame

def Obstruction (x : F2) := ∀ (l : List Move) (g : F2) (w : Walk),
  Y w=g⁻¹*reword l x*g → 4≤cyclic 0 w ∧ 4≤cyclic 1 w

theorem obstruction_of_kernel {x : F2} (n : x≠1) (e : rho (foldFree x)=1) : Obstruction x := by
  intro l g w r
  have a : Kernel w := by
    refine ⟨?_,?_⟩
    · intro t
      rw [r] at t
      exact ThreeCover.reword_ne_one l n
        (by simpa [mul_assoc] using congrArg (fun y => g*y*g⁻¹) t)
    rw [← X_one, rho_eq,r]
    simp only [map_mul,map_inv,(reword_ker l x).mpr e,map_one,mul_one,inv_mul_cancel]
  exact ⟨four a 0,four a 1⟩

def Candidate (w : Walk) := FinalTest w ∧ Obstruction (Y (Gate.testWord w))

theorem unfaithful_iff :
    (∃ b : Braid, b≠1 ∧ rho b=1) ↔ ∃ w, Candidate w ∧ Gate.zero (Y (Gate.testWord w)) := by
  constructor
  · intro h
    obtain ⟨w,n,a⟩ := negative_minimum h
    have t : Minimum (Gate.testWord w) :=
      a.conjugate _ (Flank.translated (-1) (Flank.anchored w))
        (by simp [Gate.testWord,Flank.translate,Flank.anchored])
    have b := boundary n a.reduced (anchor_hit a)
    have e := kernel_eq t.kernel
    refine ⟨w,⟨⟨⟨b,Gate.survives a ?_⟩,all_bases t.kernel.1 e⟩,
      obstruction_of_kernel t.kernel.1 e⟩,by simp [Gate.zero,t.kernel.2]⟩
    have := b.short
    rw [Flank.anchored,List.length_cons]; omega
  · rintro ⟨w,h,e⟩
    exact unfaithful_iff_final.mpr ⟨w,h.1,e⟩

theorem faithful_iff :
    Function.Injective rho ↔ ∀ w, Candidate w → ¬Gate.zero (Y (Gate.testWord w)) := by
  constructor
  · intro h w a
    exact faithful_iff_final.mp h _ a.1
  intro h
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro b hb
  by_contra hn
  obtain ⟨w,a,e⟩ := unfaithful_iff.mp ⟨b,hn,hb⟩
  exact h w a e

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
