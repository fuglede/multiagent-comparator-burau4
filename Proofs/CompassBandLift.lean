import Proofs.CompassBandDistance

/-! The affine change of stair labels lifts back to a walk, with no residual drift on the kernel. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame

theorem label_onto (v : Walk) : ∃ w, label w = v := by
  induction v with
  | nil => exact ⟨[],rfl⟩
  | cons p v ih =>
    obtain ⟨w,rfl⟩ := ih
    obtain ⟨i,_|_⟩ := p
    · exact ⟨(2*(count w).a-i,false)::w,by simp [label]⟩
    · exact ⟨(i-2*(count w).a,true)::w,by simp [label]⟩

theorem label_injective : Function.Injective label := by
  intro u
  induction u with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons p v => obtain ⟨i,_|_⟩ := p <;> simp [label] at h
  | cons p u ih =>
    intro v h
    cases v with
    | nil => obtain ⟨i,_|_⟩ := p <;> simp [label] at h
    | cons q v =>
      obtain ⟨i,_|_⟩ := p <;> obtain ⟨j,_|_⟩ := q <;> simp [label] at h
      all_goals obtain ⟨he,hv⟩ := h; obtain rfl := ih hv; simp_all

theorem label_reduced (w : Walk) :
    FreeGroup.IsReduced (label w) ↔ FreeGroup.IsReduced w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    cases w with
    | nil => obtain ⟨i,_|_⟩ := p <;> simp [label,FreeGroup.IsReduced]
    | cons q w =>
      obtain ⟨i,_|_⟩ := p <;> obtain ⟨j,_|_⟩ := q <;>
        simp only [label,FreeGroup.isReduced_cons_cons,count,down,up] at ih ⊢
      all_goals rw [ih]; simp
      all_goals omega

theorem plain_kernel (w : Walk) : rho (foldFree (plain (label w))) = 1 ↔ run w = 1 := by
  rw [rho_eq_one_iff,run_one]
  have he : action (FreeGroup.mk w) =
      A^(2*(count w).a) * folded (plain (label w)) := by
    rw [action,MonoidHom.comp_apply,plain_eq,map_mul,map_zpow]; rfl
  constructor
  · intro h
    rw [h,mul_one] at he
    have hz : 2*(count w).a = 0 := drift_zero (by rw [← he]; exact fixed_action _)
    rwa [hz,zpow_zero] at he
  · intro h
    have hc := (closed ((run_one _).mpr h)).2
    rw [hc,show start.a = 0 by rfl,mul_zero,zpow_zero,one_mul,h] at he
    exact he.symm

theorem slide_lift {w : Walk} (hn : w ≠ []) (hr : FreeGroup.IsReduced w)
    (h : run w = 1) (m r : ℤ) :
    ∃ v, label v = slide m r (label w) ∧ run v = 1 := by
  obtain ⟨v,hv⟩ := label_onto (slide m r (label w))
  refine ⟨v,hv,(plain_kernel _).mp ?_⟩
  rw [hv]
  exact (Nielsen.reword_ker [.swapBasis] _).mp (shifted_kernel hn hr h m r).2

end
end Burau4.Compass.Signal.Band
