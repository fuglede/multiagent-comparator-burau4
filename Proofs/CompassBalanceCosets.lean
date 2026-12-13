import Proofs.CompassBalanceNormal

/-! The entry test is exact on K times the square subgroup times H. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

open Gate

variable {i k : ℤ} {x y u v : F2}

theorem upper (k : ℤ) : generator 1 k ∈ H := by
  have t := H.zpow_mem (color_mem true) (-k)
  rwa [color_true,neg_neg] at t

theorem lower_mem (k : ℤ) : Left (generator (-1) k) := by
  rw [Left,show crossGen⁻¹*generator (-1) k*crossGen = axisGen^k by
    simp [generator,mul_assoc]]
  exact H.zpow_mem (color_mem false) k

theorem Alternating.factor (a : Alternating i x) (hi : i=1 ∨ i= -1) :
    x ∈ H ∨ ∃ y z, x=y*z ∧ z ∈ H ∧ Passage false (-i) 0 y := by
  induction a with
  | empty => exact .inl H.one_mem
  | @step i k x _ t n ih =>
    rcases ih (by omega) with f|⟨y,z,rfl,h,p⟩
    · rcases hi with rfl|rfl
      · exact .inl (H.mul_mem (upper k) f)
      exact .inr ⟨_,_,rfl,f,by simpa using Passage.start (d:=false) 0 n⟩
    have g : Allowed (orient false (power (-i) k)) (orient false (power (-i) 0-0)) := by
      simp only [orient,power]
      split <;> simp only [Allowed] <;> omega
    refine .inr ⟨_,z,(mul_assoc _ _ _).symm,h,?_⟩
    simpa [power] using (Passage.more (i:= -i) p 0 k g)

theorem Alternating.right (a : Alternating 1 x) (e : Gate.zero x) : x ∈ H := by
  cases a with
  | empty => exact H.one_mem
  | @step _ k x a t n =>
    rcases a.factor (by decide) with h|⟨y,z,rfl,h,p⟩
    · exact H.mul_mem (upper k) h
    rw [neg_neg] at p
    rw [← mul_assoc] at e
    exact (p.nonzero n (strip_right h e)).elim

theorem exact_cosets (a : Left u) (b : x ∈ squares) (c : v ∈ H) :
    Gate.zero (u*x*v) ↔ Gate.Split (u*x*v) := by
  refine ⟨fun z => ?_,Gate.Split.zero⟩
  have e := strip_left a (strip_right c z)
  have f : ∀ x, x ∈ H → Gate.Split (u*x*v) :=
    fun x t => ⟨_,_,a,H.mul_mem t c,mul_assoc _ _ _⟩
  rcases normal b with h|h
  · exact f x (h.right e)
  cases h with
  | empty => exact f _ H.one_mem
  | @step _ k y h _ _ =>
    rw [neg_neg] at h
    have t := h.right (strip_left (lower_mem _) e)
    exact ⟨_,_,a.mul (lower_mem k),H.mul_mem t c,by simp only [mul_assoc]⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
