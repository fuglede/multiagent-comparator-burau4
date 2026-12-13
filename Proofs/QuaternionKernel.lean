import Proofs.QuaternionCoordinates

/-! The parity test and the specialization at i together detect the
abelianization of the quaternion cover of the folding group. -/
namespace Burau4.QuaternionCover
open NormalizedReflectionFrame EvenFold
open scoped commutatorElement

theorem joint_kernel : ⁅even,even⁆ ⊓ atI.ker = ⁅cover,cover⁆ := by
  apply le_antisymm
  · intro w hw
    have he : w ∈ ⁅even,even⁆ := hw.1
    let x : cover := ⟨w,even_commutator_le he⟩
    have hh : includeEven x ∈ commutator even := by
      rw [← Subgroup.map_subtype_commutator] at he
      obtain ⟨y,hy,rfl⟩ := he
      exact hy
    have hc : coordinates (includeEven x) = 1 :=
      Group.Abelianization.commutator_le_ker coordinates hh
    have ht : vector x = 1 := by
      apply translation_injective
      rw [translation_vector,map_one]
      exact hw.2
    have hx : x ∈ commutator cover := by
      rw [← joint_ker,MonoidHom.mem_ker]
      change (coordinates (includeEven x),_) = _
      rw [hc]
      simp only [MonoidHom.comp_apply,ht,map_one]
      rfl
    rw [← Subgroup.map_subtype_commutator]
    exact ⟨x,hx,rfl⟩
  · apply le_inf (Subgroup.commutator_mono le_even le_even)
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    change atI ⁅x,y⁆ = 1
    have ex : atI x = translation (vector ⟨x,hx⟩) := (translation_vector ⟨x,hx⟩).symm
    have ey : atI y = translation (vector ⟨y,hy⟩) := (translation_vector ⟨y,hy⟩).symm
    rw [map_commutatorElement,ex,ey,← map_commutatorElement,(Commute.all _ _).commutator_eq,map_one]

theorem three_specializations :
    atNegOne.ker ⊓ atPosOneJet.ker ⊓ atI.ker = ⁅cover,cover⁆ := by
  rw [joint_kernel_eq,joint_kernel]

theorem mem_commutator_of_rho_eq_one {w : F} (h : rho (foldFree w) = 1) :
    w ∈ ⁅cover,cover⁆ := by
  rw [← joint_kernel]
  refine ⟨mem_commutator_even_of_rho_eq_one h,?_⟩
  change atI w = 1
  simp [atI,(rho_eq_one_iff w).mp h]

end Burau4.QuaternionCover
