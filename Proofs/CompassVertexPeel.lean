import Proofs.CompassVertexAxis

/-! Remove vertex conjugators and resolve the two oriented edges. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame

theorem peel {f g x u v : F2} (he : X (u*f*u⁻¹) * X x = X x * X (v*g*v⁻¹)) :
    X f * X (u⁻¹*x*v) = X (u⁻¹*x*v) * X g := by
  rw [← X_mul,← X_mul] at he ⊢
  have hh := congrArg (fun y => X u⁻¹ * y * X v) he
  simp only [← X_mul,mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left] at hh ⊢
  exact hh

theorem restore {f g x u v : F2} (he : X f * X (u⁻¹*x*v) = X (u⁻¹*x*v) * X g) :
    X (u*f*u⁻¹) * X x = X x * X (v*g*v⁻¹) := by
  have hh := congrArg (fun y => X u * y * X v⁻¹) he
  simp only [← X_mul,mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel_left] at hh ⊢
  exact hh

private theorem left_edge {x : F2} (h : X (color false) * X x = X x * X (color true)⁻¹) :
    ∃ k : ℤ, X x = X (axisGen ^ k * crossGen) := by
  have e : (color true)⁻¹ = crossGen⁻¹*axisGen*crossGen := by
    simp [color,generator,mul_assoc]
  rw [e,show color false = axisGen from rfl,← X_mul,← X_mul] at h
  have he : X axisGen * X (x*crossGen⁻¹) = X (x*crossGen⁻¹) * X axisGen := by
    rw [← X_mul,← mul_assoc,X_mul _ crossGen⁻¹,h,← X_mul,← X_mul,mul_assoc,
      mul_inv_cancel_right,mul_assoc]
  obtain ⟨k,hk⟩ := centralizer he
  exact ⟨k,by rw [X_mul,← hk,← X_mul,inv_mul_cancel_right]⟩

private theorem flip {f g x : F2} (h : X f * X x = X x * X g⁻¹) :
    X g * X x⁻¹ = X x⁻¹ * X f⁻¹ := by
  rw [← X_mul,← X_mul,folded_eq,map_mul,map_mul,map_inv] at h
  rw [← X_mul,← X_mul,folded_eq,map_mul,map_mul,map_inv,map_inv]
  simpa only [mul_inv_rev,inv_inv] using (congrArg Inv.inv h).symm



def Edge (x : F2) := ∃ u ∈ H, ∃ v ∈ H, ∃ i : ℤ, (i=1 ∨ i= -1) ∧
  X x = X (u * crossGen ^ i * v)

theorem pure_edge {x : F2} {d e : Bool} (h : X (color d) * X x = X x * X (color e)⁻¹) :
    Edge x := by
  cases d <;> cases e
  · exact (no_reverse x h).elim
  · obtain ⟨k,hk⟩ := left_edge h
    exact ⟨axisGen ^ k,H.zpow_mem (color_mem false) k,1,H.one_mem,1,.inl rfl,
      by rw [zpow_one,mul_one,hk]⟩
  · obtain ⟨k,hk⟩ := left_edge (flip h)
    refine ⟨1,H.one_mem,(axisGen ^ k)⁻¹,H.inv_mem (H.zpow_mem (color_mem false) k),-1,.inr rfl,?_⟩
    rw [one_mul,zpow_neg_one,← mul_inv_rev,folded_eq,map_inv,← folded_eq.mp hk,map_inv,inv_inv]
  · have c : color true = crossGen⁻¹ * axisGen⁻¹ * (crossGen⁻¹)⁻¹ := by simp [color,generator]
    have b : (color true)⁻¹ = crossGen⁻¹ * axisGen * (crossGen⁻¹)⁻¹ := by
      simp [color,generator,mul_assoc]
    rw [b,c] at h
    have hu := peel h
    rw [← X_mul,← X_mul,folded_eq,map_mul,map_mul folded (_ * _ * _),map_inv folded axisGen] at hu
    apply False.elim
    apply no_reverse ((crossGen⁻¹)⁻¹ * x * crossGen⁻¹)
    rw [← X_mul,← X_mul,folded_eq,map_mul,map_mul folded (_ * _ * _),map_inv folded axisGen]
    rw [eq_mul_inv_iff_mul_eq,mul_assoc,← hu,mul_inv_cancel_left]

end
end Burau4.Compass.Signal.Band.Spectrum
