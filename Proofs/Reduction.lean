import Proofs.Determinant
import Proofs.Folding
import Proofs.FoldKernel
import Proofs.FoldGenerators
import Proofs.Specialization
import Proofs.ThreeStrand

/-! A reduction from four-strand faithfulness to freeness of two Laurent matrices. -/
namespace Burau4

open Gen

/-- Identify the kernel of the split fold with the free group on the two folding braids. -/
noncomputable def foldKernelEquiv : FreeGroup Bool ≃* foldToThree.ker :=
  (MonoidHom.ofInjective foldFree_injective).trans
    (MulEquiv.subgroupCongr foldToThree_ker_eq_range.symm)

@[simp] theorem foldKernelEquiv_coe (w : FreeGroup Bool) :
    (foldKernelEquiv w : Braid) = foldFree w := rfl

/-- The determinant and the two-dimensional specialization detect the folded braid. -/
theorem fold_eq_one_of_rho_eq_one {x : Braid} (hx : rho x = 1) : fold x = 1 := by
  have he : exponentSum.comp fold = exponentSum := by
    apply hom_ext
    intro i
    cases i <;> simp [foldGen]
  exact ThreeStrand.eq_one_of_matrix_and_writhe sigma121 modularMatrix exponentSum
    modular_s1 modular_s2 (exponentSum_sigma _) (exponentSum_sigma _) (fold_mem_three x)
    ((modular_fold x).trans (modular_eq_one_of_rho_eq_one hx))
    ((DFunLike.congr_fun he x).trans (exponentSum_eq_one_of_rho_eq_one hx))

/-- Any braid killed by the integral Burau representation folds to the identity. -/
theorem rho_ker_le_foldToThree_ker : rho.ker ≤ foldToThree.ker := by
  rw [← fold_ker_eq_foldToThree_ker]
  exact fun _ hx => fold_eq_one_of_rho_eq_one hx

theorem rho_ker_le_foldFree_range : rho.ker ≤ foldFree.range := by
  rw [← foldToThree_ker_eq_range]
  exact rho_ker_le_foldToThree_ker

/-- Every kernel braid has a unique expression as a free group element on A and B. -/
theorem kernel_word {x : Braid} (hx : rho x = 1) : ∃! w, foldFree w = x := by
  obtain ⟨w, hw⟩ := rho_ker_le_foldFree_range hx
  exact ⟨w, hw, fun _ h => foldFree_injective (h.trans hw.symm)⟩

/-- The issue left after folding is precisely injectivity on the rank-two free group. -/
theorem faithful_iff_free : Faithful ↔ Function.Injective (rho.comp foldFree) := by
  refine ⟨fun h => h.comp foldFree_injective, fun h => ?_⟩
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  obtain ⟨w, rfl, _⟩ := kernel_word hx
  have image_eq : (rho.comp foldFree) w = (rho.comp foldFree) 1 := by
    rw [map_one]
    exact hx
  simp [h image_eq]

end Burau4
