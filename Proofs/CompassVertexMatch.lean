import Proofs.CompassVertexRim

/-! The line action determines both members of an intertwining pair. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame

structure Pair (x f g : F2) : Prop where
  left : f ∈ H
  right : g ∈ H
  eq : X f * X x = X x * X g

variable {x f g f' g' : F2}

theorem Pair.iff (h : Pair x f g) : folded f = folded x * folded g * (folded x)⁻¹ := by
  have he := h.eq
  rwa [← X_mul,← X_mul,folded_eq,map_mul,map_mul,← eq_mul_inv_iff_mul_eq] at he

theorem pair_iff (a : f ∈ H) (b : g ∈ H) :
    Pair x f g ↔ folded f = MulAut.conj (folded x) (folded g) := by
  refine ⟨fun h => h.iff, fun h => ⟨a,b,?_⟩⟩
  rw [← X_mul,← X_mul,folded_eq,map_mul,map_mul,h,MulAut.conj_apply,inv_mul_cancel_right]

theorem Pair.zpow (h : Pair x f g) (k : ℤ) : Pair x (f^k) (g^k) := by
  rw [pair_iff (H.zpow_mem h.left k) (H.zpow_mem h.right k),map_zpow,map_zpow,map_zpow,
    (pair_iff h.left h.right).mp h]

theorem Pair.quotient (h : Pair x f g) (h' : Pair x f' g') :
    Pair x (f*f'⁻¹) (g*g'⁻¹) := by
  rw [pair_iff (H.mul_mem h.left (H.inv_mem h'.left)) (H.mul_mem h.right (H.inv_mem h'.right)),
    map_mul,map_mul,map_inv,map_inv,map_mul,map_inv,(pair_iff h.left h.right).mp h,
    (pair_iff h'.left h'.right).mp h']

theorem Pair.line_nontrivial (h : Pair x f g) (hm : Moves x) (hn : f ≠ 1) :
    X f 0 0 ≠ 1 := by
  have a := vertex_of_mem h.left
  have b := vertex_of_mem h.right
  obtain ⟨k,s⟩ := scalar a
  obtain ⟨l,t⟩ := scalar b
  have hk := (classify h.left hn (two_splits a b s t hm h.eq).1).1
  intro he
  rw [he,← T_zero] at s
  have := T_inj s
  omega

theorem Pair.unique (h : Pair x f g) (h' : Pair x f' g') (hm : Moves x)
    (he : X f 0 0 = X f' 0 0) : f = f' ∧ g = g' := by
  have a := vertex_of_mem h.left
  have b := vertex_of_mem h'.left
  have hf : f = f' := by
    by_contra hn
    apply (h.quotient h').line_nontrivial hm (fun e => hn (mul_inv_eq_one.mp e))
    have hu := X_mul f' f'⁻¹
    rw [mul_inv_cancel,X_one] at hu
    rw [X_mul,← show (1:M) 0 0 = 1 from rfl,hu]
    simp [Matrix.mul_apply,Fin.sum_univ_three,a.top.1,a.top.2,b.top.1,b.top.2,he]
  refine ⟨hf,inj_H h.right h'.right ?_⟩
  apply (MulAut.conj (folded x)).injective
  rw [← (pair_iff h.left h.right).mp h,← (pair_iff h'.left h'.right).mp h',hf]

end
end Burau4.Compass.Signal.Band.Spectrum
