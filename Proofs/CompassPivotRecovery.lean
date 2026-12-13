import Proofs.CompassPivotSignature

/-! Recover a path from just one transported line, modulo trailing P's. This property is equivalent to faithfulness. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

variable {l r : List Bool}

def core (w : List Bool) := (trimLeft w.reverse).reverse

theorem core_rooted (w : List Bool) : rooted (core w) := by
  induction w using List.reverseRecOn with
  | nil => exact .inl rfl
  | append_singleton w d ih =>
    cases d
    · exact .inr ⟨w,by simp [core,trimLeft]⟩
    · simpa [core,trimLeft] using ih

theorem scalar_core (w : List Bool) : ∃ p : ℤ[X], p ≠ 0 ∧
    OpenSlot.rightSide w = p • OpenSlot.rightSide (core w) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨1,one_ne_zero,(one_smul (ℤ[X]) _).symm⟩
  | append_singleton w d ih =>
    cases d
    · have h : core (w++[false]) = w++[false] := by simp [core,trimLeft]
      exact ⟨1,one_ne_zero,by rw [h,one_smul]⟩
    · obtain ⟨p,hp,he⟩ := ih
      have h : core (w++[true]) = core w := by simp [core,trimLeft]
      refine ⟨-p,neg_ne_zero.mpr hp,?_⟩
      have ht : pencil [true] * OpenSlot.vec true = (-1 : ℤ[X]) • OpenSlot.vec true := by
        simpa using OpenSlot.vec_pow true 1
      rw [h,OpenSlot.rightSide,pencil_append,mul_assoc,ht,mul_smul_comm,← OpenSlot.rightSide,
        he,← mul_smul,neg_one_mul]

theorem sameLine.core_eq (h : sameLine l r true) (hf : Faithful) : core l = core r := by
  apply sameLine.injective hf _ (core_rooted l) (core_rooted r)
  obtain ⟨p,hp,he⟩ := scalar_core l
  obtain ⟨q,hq,hg⟩ := scalar_core r
  obtain ⟨x,y,hx,hy,ht⟩ := h
  change x • OpenSlot.rightSide l = y • OpenSlot.rightSide r at ht
  rw [he,hg,← mul_smul,← mul_smul] at ht
  exact ⟨_,_,mul_ne_zero hx hp,mul_ne_zero hy hq,ht⟩

theorem agrees_of_core_eq (h : core l = core r) : agrees l r := by
  obtain ⟨p,hp,he⟩ := scalar_core l
  obtain ⟨q,hq,hg⟩ := scalar_core r
  apply agrees_iff.mpr
  refine ⟨q,p,hq,hp,?_⟩
  change q • OpenSlot.rightSide l = p • OpenSlot.rightSide r
  rw [he,hg,h,smul_comm]

theorem faithful_iff_rooted :
    Faithful ↔ ∀ l r, rooted l → rooted r → agrees l r → l = r := by
  refine ⟨fun hf _ _ hl hr h => (agrees_iff.mp h).injective hf hl hr,fun h => ?_⟩
  apply faithful_iff_free_monoid.mpr
  intro l r e
  have he : pencil (l++[false]) = pencil (r++[false]) := by rw [pencil_append,pencil_append,e]
  exact List.append_cancel_right (h _ _ (.inr ⟨l,rfl⟩) (.inr ⟨r,rfl⟩)
    (sameLine_of_scale (congrArg (Match.lift 0) he) true).agrees)

theorem faithful_iff_core :
    Faithful ↔ ∀ l r, agrees l r ↔ core l = core r := by
  refine ⟨fun hf _ _ => ⟨fun h => (agrees_iff.mp h).core_eq hf,agrees_of_core_eq⟩,
    fun h => faithful_iff_rooted.mpr ?_⟩
  have he (w : List Bool) (hw : rooted w) : core w = w := by
    rcases hw with rfl|⟨t,rfl⟩ <;> simp [core,trimLeft]
  intro l r hl hr ha
  simpa only [he l hl,he r hr] using (h _ _).mp ha

end
end Burau4.Compass.Pivot
