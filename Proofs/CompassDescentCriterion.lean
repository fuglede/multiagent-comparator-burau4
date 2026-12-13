import Proofs.CompassDescentCuts

/-! Challenge equivalences with the restrictions from the two Laurent ends. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

open NormalizedReflectionFrame Flank Nielsen

def allTurns (x : F2) := ∀ (l : List Move) (g : F2) (w : Walk),
  Y w=g⁻¹*reword l x*g → filterWalk w

theorem allTurns_kernel {x : F2} (n : x≠1) (e : rho (foldFree x)=1) : allTurns x := by
  intro l g w r
  apply filter_kernel
  refine ⟨?_,?_⟩
  · intro t
    rw [r] at t
    exact ThreeCover.reword_ne_one l n
      (by simpa [mul_assoc] using congrArg (fun y => g*y*g⁻¹) t)
  rw [← X_one,rho_eq,r]
  simp only [map_mul,map_inv,(reword_ker l x).mpr e,map_one,mul_one,inv_mul_cancel]

def survivor (w : Walk) := Parity.Test w ∧ located (Gate.testWord w) ∧
  allTurns (Y (Gate.testWord w))

theorem unfaithful_iff_survivor :
    (∃ b : Braid, b≠1 ∧ rho b=1) ↔ ∃ w, survivor w ∧ Gate.zero (Y (Gate.testWord w)) := by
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
    exact ⟨w,⟨r,kernel_located t.kernel t.reduced,allTurns_kernel t.kernel.1 e⟩,
      by simp [Gate.zero,t.kernel.2]⟩
  · rintro ⟨w,h,e⟩
    exact unfaithful_iff_test.mpr ⟨w,h.1,e⟩

theorem faithful_iff_survivor :
    Function.Injective rho ↔ ∀ w, survivor w → ¬Gate.zero (Y (Gate.testWord w)) := by
  constructor
  · intro h w a
    exact faithful_iff_test.mp h _ a.1
  intro h
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro b hb
  by_contra hn
  obtain ⟨w,a,e⟩ := unfaithful_iff_survivor.mp ⟨b,hn,hb⟩
  exact h w a e

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
