import Proofs.CompassFlankCount

/-! Normalize a shortest counterexample by conjugating, rotating and inverting its walk. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def Kernel (w : Walk) := Y w ≠ 1 ∧ X (Y w) = 1

structure Minimum (w : Walk) : Prop where
  kernel : Kernel w
  least : ∀ t : Walk, Kernel t → w.length ≤ t.length

theorem exists_minimum (h : ∃ b : Braid, b≠1 ∧ rho b=1) : ∃ w, Minimum w := by
  classical
  obtain ⟨b,hb,h⟩ := h
  obtain ⟨x,rfl,_⟩ := kernel_word h
  have e : X x = X 1 := rho_eq.mpr (by rw [map_one,map_one,h])
  obtain ⟨w,_,rfl⟩ := hit_word (x:=x) (by simp [hit,cut,e,X_one])
  rw [X_one] at e
  have g : ∃ n, ∃ t, Kernel t ∧ t.length=n :=
    ⟨_,w,⟨fun z => hb (by rw [z,map_one]),e⟩,rfl⟩
  obtain ⟨v,a,t⟩ := Nat.find_spec g
  exact ⟨v,a,fun u hu => t.symm ▸ Nat.find_min' g ⟨_,hu,rfl⟩⟩

theorem Minimum.reduced {w : Walk} (h : Minimum w) : FreeGroup.IsReduced w := by
  rw [FreeGroup.isReduced_iff_not_step]
  intro v g
  have a : Y w=Y v := by
    rw [← schreier_word,← schreier_word]
    exact congrArg schreier (FreeGroup.Red.exact.mpr ⟨_,g.to_red,.refl⟩)
  have f := h.kernel
  unfold Kernel at f
  rw [a] at f
  have := h.least v f
  have := g.length
  omega

theorem Minimum.conjugate {v w : Walk} (h : Minimum w) (g : F2)
    (e : Y v=g⁻¹*Y w*g) (l : v.length=w.length) : Minimum v := by
  refine ⟨⟨?_,?_⟩,fun t ht => l ▸ h.least t ht⟩
  · rw [e]
    intro a
    apply h.kernel.1
    have := congrArg (fun x => g*x*g⁻¹) a
    simpa [mul_assoc] using this
  · rw [e,X_mul,X_mul,h.kernel.2,mul_one,← X_mul,inv_mul_cancel,X_one]

theorem Minimum.rotate {v w : Walk} (h : Minimum (v++w)) : Minimum (w++v) := by
  apply h.conjugate (Y v)
  · simp [Y_append]
  · simp [add_comm]

theorem Minimum.reverse {w : Walk} (h : Minimum w) : Minimum (reverseSigns w) := by
  have e : (reverseSigns w).length=w.length := by
    clear h
    induction w with
    | nil => rfl
    | cons p l ih => obtain ⟨i,d⟩ := p; simp [reverseSigns,ih]
  refine ⟨⟨by rw [Y_reverse]; exact inv_ne_one.mpr h.kernel.1,?_⟩,fun t ht => e ▸ h.least t ht⟩
  rw [Y_reverse,← mul_one (X _),← h.kernel.2,← X_mul,inv_mul_cancel,X_one]
  exact h.kernel.2.symm

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
