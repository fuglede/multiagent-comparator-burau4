import Proofs.CompassGateSplit

/-! On negative levels the only exceptional products use the single label minus one. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open Flank

theorem negative_keeps {w : Walk} (h : Negative w) : Keeps (Y w) 1 := by
  induction w with
  | nil => exact Keeps.one
  | cons p w ih =>
    obtain ⟨i,d⟩ := p
    have e : i < 0 := h (i,d) (by simp)
    have t : Keeps (generator i (-1)) 1 :=
      ⟨FreeGroup.of i,FreeGroup.lift_apply_of,by simp [erase,show ¬(i=0 ∨ i=1) by omega]⟩
    have a := ih (fun q b => h q (List.mem_cons_of_mem _ b))
    rw [Y_cons]
    cases d
    · have b := t.inv
      rw [gen_inv,neg_neg,inv_one] at b
      exact (one_mul (1:F2)) ▸ b.mul a
    exact (one_mul (1:F2)) ▸ t.mul a

theorem translate_reduced (s : ℤ) {w : Walk} (h : FreeGroup.IsReduced w) :
    FreeGroup.IsReduced (Flank.translate s w) := by
  induction w with
  | nil => exact h
  | cons p w ih =>
    cases w with
    | nil => simp [Flank.translate,FreeGroup.IsReduced]
    | cons q w =>
      obtain ⟨a,b⟩ := FreeGroup.isReduced_cons_cons.mp h
      exact FreeGroup.isReduced_cons_cons.mpr ⟨fun e => a (add_right_cancel e),ih b⟩

theorem left_levels {w : Walk} (h : FreeGroup.IsReduced w) :
    Left (Y w) ↔ ∀ i d, (i,d) ∈ w → i= -1 ∨ i=0 := by
  rw [Left,show crossGen⁻¹*Y w*crossGen=Y (Flank.translate 1 w) by rw [Flank.translated,zpow_one],
    mem_iff (translate_reduced _ h),off_iff]
  constructor
  · intro t i d m
    have e := t (i+1) d (List.mem_map.mpr ⟨(i,d),m,rfl⟩)
    omega
  · intro t i d m
    obtain ⟨⟨j,e⟩,hm,r⟩ := List.mem_map.mp m
    have : j+1=i := (Prod.mk.inj r).1
    have := t j e hm
    omega

theorem negative_probe {w : Walk} (n : Negative w) (r : FreeGroup.IsReduced w) :
    probe (Y w) = 1 ↔ ∀ i d, (i,d) ∈ w → i= -1 := by
  constructor
  · intro t i d h
    have a := split_of_one (negative_keeps n) t
    rw [inv_one,mul_one,left_levels r] at a
    have e : i<0 := n (i,d) h
    have := a i d h
    omega
  intro t
  apply Split.one
  exact ⟨_,1,(left_levels r).mpr (fun i d h => .inl (t i d h)),H.one_mem,(mul_one _).symm⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
