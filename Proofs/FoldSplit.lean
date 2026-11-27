import Statement.Fold

/-! The fold retracts onto the standard three-strand subgroup. -/

namespace Burau4

open Gen

theorem foldToThree_comp_section : foldToThree.comp threeSection = MonoidHom.id Braid3 := by
  apply PresentedGroup.ext
  intro i
  change foldToThree (threeSection (sigmaThree i)) = sigmaThree i
  cases i <;> simp

theorem threeSection_injective : Function.Injective threeSection :=
  (show Function.LeftInverse foldToThree threeSection from
    fun x => DFunLike.congr_fun foldToThree_comp_section x).injective

theorem fold_ker_eq_foldToThree_ker : fold.ker = foldToThree.ker := by
  ext x
  change threeSection (foldToThree x) = 1 ↔ foldToThree x = 1
  rw [← threeSection.map_one, threeSection_injective.eq_iff]

theorem fold_mem_three (x : Braid) : fold x ∈ Subgroup.closure {sigma s1, sigma s2} := by
  change x ∈ (Subgroup.closure {sigma s1, sigma s2}).comap fold
  apply PresentedGroup.generated_by
  intro g
  change fold (sigma g) ∈ Subgroup.closure {sigma s1, sigma s2}
  rw [fold_sigma]
  apply Subgroup.subset_closure
  cases g <;> simp [foldGen]

end Burau4
