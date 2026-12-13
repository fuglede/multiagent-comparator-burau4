import Proofs.CompassVertexPrimitive

/-! A peripheral intersection outside the vertex produces a kernel braid. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


def witness (z : F2) := foldFree (loop*z*(z*loop)⁻¹)

theorem certify {z : F2} (hz : z ∉ H) (h : X loop * X z = X z * X loop) :
    witness z ≠ 1 ∧ rho (witness z) = 1 := by
  constructor
  · intro he
    have hc : Commute loop z :=
      mul_inv_eq_one.mp (foldFree_injective (he.trans (map_one foldFree).symm))
    obtain ⟨k,rfl⟩ := free_centralizer.mp hc
    exact hz (H.zpow_mem loop_mem _)
  · rw [witness,map_mul,map_inv,map_mul,map_inv,mul_inv_eq_one,← rho_eq,X_mul,X_mul,h]

theorem Rim.witness {x : F2} (h : Rim x) (hx : x ∉ H) :
    ∃ b : Braid, b ≠ 1 ∧ rho b = 1 := by
  obtain ⟨u,hu,v,hv,he⟩ := h
  refine ⟨_,certify (z := u⁻¹*x*v) ?_ he⟩
  intro hm
  have hh := H.mul_mem (H.mul_mem hu hm) (H.inv_mem hv)
  exact hx (by simpa [mul_assoc] using hh)

theorem moved_witness {x : F2} (hm : Moves x) (h : Meets x) (hx : X x 0 0 ≠ 0) :
    ∃ b : Braid, b ≠ 1 ∧ rho b = 1 := by
  apply ((kinds hm h).resolve_left (fun e => hx e.zero)).witness
  intro hu
  exact hm.elim (fun h => h (vertex_of_mem hu).side.1) (fun h => h (vertex_of_mem hu).side.2)

theorem faithful_iff_rim : Function.Injective rho ↔ ∀ x, Rim x → x ∈ H := by
  constructor
  · intro h x hx
    by_contra hn
    obtain ⟨b,hb,he⟩ := hx.witness hn
    exact hb (h (he.trans (map_one rho).symm))
  · intro h
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro b hb
    obtain ⟨x,rfl,_⟩ := kernel_word hb
    have he : X x = X 1 := rho_eq.mpr (by rw [map_one,map_one]; exact hb)
    have hx : Rim x := ⟨1,H.one_mem,1,H.one_mem,by simp [he,X_one]⟩
    exact show foldFree x = 1 by rw [inj_H (h x hx) H.one_mem (folded_eq.mp he),map_one]

end
end Burau4.Compass.Signal.Band.Spectrum
