import Proofs.CompassParityExact

/-! Both scans constrain all rotations and Nielsen images of a possible kernel witness. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

open NormalizedReflectionFrame Flank Nielsen

def restricted (w : Walk) := separated w ∧
  ∀ u v, w=u++v → complete u=false ∨ complete (reverseSigns v)=false

theorem restrict_kernel {w : Walk} (h : Kernel w) : restricted w := by
  refine ⟨separation (kernel_eq h),?_⟩
  rintro u v rfl
  by_cases a : complete u=true
  · right
    apply Bool.eq_false_iff.mpr
    intro b
    apply no_quotient h.1 (kernel_eq h) _ _ (complete_readable a) (complete_readable b)
    rw [Y_append,Y_reverse,inv_inv]
  exact .inl (Bool.eq_false_iff.mpr a)

def all_scans (x : F2) := ∀ (l : List Move) (g : F2) (w : Walk),
  Y w=g⁻¹*reword l x*g → restricted w

theorem scans_of_kernel {x : F2} (n : x≠1) (e : rho (foldFree x)=1) : all_scans x := by
  intro l g w r
  apply restrict_kernel
  refine ⟨?_,?_⟩
  · intro t
    rw [r] at t
    exact ThreeCover.reword_ne_one l n
      (by simpa [mul_assoc] using congrArg (fun y => g*y*g⁻¹) t)
  rw [← X_one,rho_eq,r]
  simp only [map_mul,map_inv,(reword_ker l x).mpr e,map_one,mul_one,inv_mul_cancel]

def Test (w : Walk) := Candidate w ∧ all_scans (Y (Gate.testWord w))

theorem unfaithful_iff_test :
    (∃ b : Braid, b≠1 ∧ rho b=1) ↔ ∃ w, Test w ∧ Gate.zero (Y (Gate.testWord w)) := by
  constructor
  · intro h
    obtain ⟨w,n,a⟩ := negative_minimum h
    have t : Minimum (Gate.testWord w) :=
      a.conjugate _ (Flank.translated (-1) (Flank.anchored w))
        (by simp [Gate.testWord,Flank.translate,Flank.anchored])
    have b := boundary n a.reduced (anchor_hit a)
    have e := kernel_eq t.kernel
    refine ⟨w,⟨⟨⟨⟨b,Gate.survives a ?_⟩,all_bases t.kernel.1 e⟩,
      obstruction_of_kernel t.kernel.1 e⟩,scans_of_kernel t.kernel.1 e⟩,
      by simp [Gate.zero,t.kernel.2]⟩
    have := b.short
    rw [Flank.anchored,List.length_cons]; omega
  · rintro ⟨w,h,e⟩
    exact unfaithful_iff.mpr ⟨w,h.1,e⟩

theorem faithful_iff_test :
    Function.Injective rho ↔ ∀ w, Test w → ¬Gate.zero (Y (Gate.testWord w)) := by
  constructor
  · intro h w a
    exact faithful_iff.mp h _ a.1
  intro h
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro b hb
  by_contra hn
  obtain ⟨w,a,e⟩ := unfaithful_iff_test.mp ⟨b,hn,hb⟩
  exact h w a e

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
