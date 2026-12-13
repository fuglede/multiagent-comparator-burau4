import Proofs.CompassSignalEmbed

/-! The entire Burau kernel is obtained from signed singleton products. -/
namespace Burau4.Compass.Signal
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame

def action : Words →* Mˣ := folded.comp embed
def braid : Words →* Braid := foldFree.comp embed

theorem braid_injective : Function.Injective braid := foldFree_injective.comp embed_injective

theorem action_of (i : ℤ) : action (FreeGroup.of i) = atom i * swap := by
  have hp := congrArg rep (pass (-i))
  simp only [map_mul,map_zpow,rep_a,rep_S,neg_neg] at hp
  have he : (folded crossGen)⁻¹ = E * swap := by
    have hh : folded crossGen = swap * E := by rw [E,← mul_assoc,swap_square,one_mul]; rfl
    rw [hh,mul_inv_rev,E_inv,swap_inv]
  rw [action,MonoidHom.comp_apply,embed_of,map_mul,map_mul,map_zpow,map_inv,he]
  change A^i * (E * swap) * A^i = _
  rw [atom,mul_assoc,mul_assoc,← hp]
  simp only [mul_assoc]

theorem fixed_action (w : Words) : Fixed (action w) := by
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; exact fixed_one
  | of i => rw [action_of]; exact (fixed_atom i).mul fixed_swap
  | inv_of i _ =>
    rw [map_inv,action_of,mul_inv_rev,swap_inv,atom_inv]
    exact fixed_swap.mul (fixed_atom i)
  | mul u v a b => rw [map_mul]; exact a.mul b

theorem braid_iff (w : Words) : rho (braid w) = 1 ↔ action w = 1 :=
  rho_eq_one_iff _

theorem from_kernel {x : Braid} (hx : rho x = 1) :
    ∃! w : Words, action w = 1 ∧ braid w = x := by
  obtain ⟨u,rfl,_⟩ := kernel_word hx
  obtain ⟨w,j,he⟩ := collect u 0
  rw [zpow_zero,one_mul] at he
  have hu := (rho_eq_one_iff u).mp hx
  rw [he,map_mul,map_zpow] at hu
  have ha : A^j = action w⁻¹ := by
    rw [map_inv]
    exact eq_inv_of_mul_eq_one_right hu
  have hj : j = 0 := drift_zero (by rw [ha]; exact fixed_action _)
  rw [hj,zpow_zero,mul_one] at he
  refine ⟨w,⟨(braid_iff w).mp (by rwa [he] at hx),by rw [he]; rfl⟩,?_⟩
  exact fun v hv => braid_injective (by rw [hv.2,he]; rfl)

theorem faithful_iff_action : Function.Injective rho ↔ Function.Injective action := by
  constructor
  · intro h
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro w hw
    exact show w = 1 from braid_injective
      (h (((braid_iff _).mpr hw).trans (by rw [map_one,map_one])))
  · intro h
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro x hx
    obtain ⟨w,⟨hw,rfl⟩,_⟩ := from_kernel hx
    have he := h (hw.trans (map_one action).symm)
    exact show braid w = 1 by rw [he,map_one]

end
end Burau4.Compass.Signal
