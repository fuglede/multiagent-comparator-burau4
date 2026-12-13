import Proofs.CompassMismatchPeak

/-! Strengthened challenge equivalences with the last peak and cut tests in all Nielsen coordinates. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation
noncomputable section

open NormalizedReflectionFrame Flank Nielsen

def restricted (w : Walk) :=
  (FreeGroup.IsReduced w → ∀ b, forcedPeak b w) ∧
  ∀ (u v : Walk) (b : Bool), w=u++v →
    (check b u=true → succeeds b (reverseSigns v)=false) ∧
    (GapOrder.check b u=true → GapOrder.check b (reverseSigns v)=false)

theorem restrictions {w : Walk} (h : Kernel w) : restricted w := by
  refine ⟨kernel_peak h,?_⟩
  rintro u v b rfl
  refine ⟨fun g => Bool.eq_false_iff.mpr (fun z => no_cut h g z),?_⟩
  intro g
  exact Bool.eq_false_iff.mpr fun z => GapOrder.no_cut h (use_check g) (use_check z)

def allPeaks (x : F2) := ∀ (l : List Move) (g : F2) (w : Walk),
  Y w=g⁻¹*reword l x*g → restricted w

theorem allPeaks_kernel {x : F2} (n : x≠1) (e : rho (foldFree x)=1) : allPeaks x := by
  intro l g w r
  apply restrictions
  refine ⟨?_,?_⟩
  · intro t
    rw [r] at t
    exact ThreeCover.reword_ne_one l n
      (by simpa [mul_assoc] using congrArg (fun y => g*y*g⁻¹) t)
  rw [← X_one,rho_eq,r]
  simp only [map_mul,map_inv,(reword_ker l x).mpr e,map_one,mul_one,inv_mul_cancel]

def candidate (w : Walk) :=
  Descent.survivor w ∧ allPeaks (Y (Gate.testWord w))

theorem unfaithful_iff_candidate :
    (∃ b : Braid, b≠1 ∧ rho b=1) ↔ ∃ w, candidate w ∧ Gate.zero (Y (Gate.testWord w)) := by
  constructor
  · intro h
    obtain ⟨w,n,a⟩ := negative_minimum h
    have t : Minimum (Gate.testWord w) :=
      a.conjugate _ (Flank.translated (-1) (Flank.anchored w))
        (by simp [Gate.testWord,Flank.translate,Flank.anchored])
    have b := boundary n a.reduced (anchor_hit a)
    have e := kernel_eq t.kernel
    have r : Parity.Test w := by
      refine ⟨⟨⟨⟨b,Gate.survives a ?_⟩,all_bases t.kernel.1 e⟩,
        obstruction_of_kernel t.kernel.1 e⟩,scans_of_kernel t.kernel.1 e⟩
      have := b.short
      rw [Flank.anchored,List.length_cons]; omega
    exact ⟨w,⟨⟨r,kernel_located t.kernel t.reduced,allTurns_kernel t.kernel.1 e⟩,
      allPeaks_kernel t.kernel.1 e⟩,by simp [Gate.zero,t.kernel.2]⟩
  · rintro ⟨w,h,e⟩
    exact unfaithful_iff_survivor.mpr ⟨w,h.1,e⟩

theorem faithful_iff_candidate :
    Function.Injective rho ↔ ∀ w, candidate w → ¬Gate.zero (Y (Gate.testWord w)) := by
  constructor
  · intro h w a
    exact faithful_iff_survivor.mp h _ a.1
  intro h
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro b hb
  by_contra hn
  obtain ⟨w,a,e⟩ := unfaithful_iff_candidate.mp ⟨b,hn,hb⟩
  exact h w a e

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
