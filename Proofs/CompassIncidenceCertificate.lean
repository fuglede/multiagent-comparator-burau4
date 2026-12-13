import Proofs.CompassIncidencePlane

/-! One scalar equation detects a kernel braid outside the free vertex subgroup. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame

theorem rigid {x : F2} (hx : hit x) (h : shear 1 (transported x) = transported x) : x ∈ H := by
  have ht := (fixed_iff _).mpr loop_mem
  rw [transported,map_mul,map_mul,map_inv,ht] at h
  have hc : Commute loop (shear 1 x * x⁻¹) := by
    have hu := congrArg (fun y => shear 1 x * y * x⁻¹) h
    simpa only [Commute,SemiconjBy,mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel_left] using hu
  obtain ⟨k,hk⟩ := free_centralizer.mp hc
  change loop^k = shear 1 x * x⁻¹ at hk
  have he : shear 1 x = loop^k*x := by rw [hk,inv_mul_cancel_right]
  have h₀ := (shear_side x).1
  have a := (vertex_of_mem (H.zpow_mem loop_mem k)).top
  have b : X (loop^k) 0 0 = T (-(2*k)) := index_loop.zpow loop_mem k
  rw [he,X_mul,Matrix.mul_apply,Fin.sum_univ_three,a.1,a.2,b,zero_mul,zero_mul,
    add_zero,add_zero] at h₀
  have e := mul_right_cancel₀ (nonzero_of_base (hit_base hx)) (h₀.trans (one_mul _).symm)
  rw [← T_zero] at e
  have := T_inj e
  exact mem_of_fixed (by rw [he,show k = 0 by omega,zpow_zero,one_mul])

def candidate (x : F2) := foldFree (shear 1 (transported x) * (transported x)⁻¹)

theorem certificate {x : F2} (hx : hit x) (hn : x ∉ H) :
    candidate x ≠ 1 ∧ rho (candidate x) = 1 := by
  constructor
  · intro he
    exact hn (rigid hx (mul_inv_eq_one.mp (foldFree_injective (he.trans (map_one foldFree).symm))))
  · rw [candidate,map_mul,map_inv,map_mul,map_inv,mul_inv_eq_one,← rho_eq]
    exact fixed_matrix (hit_transport hx)

theorem hit_mem {x : F2} (h : x ∈ H) : hit x := by
  obtain ⟨p,q⟩ := (vertex_of_mem h).side
  rw [hit,cut,p,q,zero_add]

theorem faithful_iff_cut : Function.Injective rho ↔ ∀ x, hit x → x ∈ H := by
  refine ⟨fun h x hx => ?_,fun h => ?_⟩
  · by_contra hn
    obtain ⟨a,b⟩ := certificate hx hn
    exact a (h (b.trans (map_one rho).symm))
  · apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro b hb
    obtain ⟨x,rfl,_⟩ := kernel_word hb
    have he : X x = X 1 := rho_eq.mpr (by rw [map_one,map_one]; exact hb)
    have hx : hit x := by simp [hit,cut,he,X_one]
    exact show foldFree x = 1 by rw [inj_H (h x hx) H.one_mem (folded_eq.mp he),map_one]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
