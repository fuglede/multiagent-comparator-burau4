import Proofs.NormalizedReflectionFrame
import Proofs.OddCharpoly
import Proofs.MatrixAnisotropyBridge
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.Group

/-! A trace criterion for kernel words made by simultaneous inversion. -/
namespace Burau4.HalfTurnTrace

open NormalizedReflectionFrame

/-- The ordinary Laurent trace suffices to detect a half-turn kernel word. -/
theorem trace_iff_kernel (w : F) :
    (odd w).val.trace = 1 ↔ rho (foldFree (w * invertGenerators w)) = 1 := by
  rw [rho_eq_one_iff, folded_half_turn]
  constructor
  · intro ht
    have hti : (odd w)⁻¹.val.trace = 1 := by
      rw [trace_inv_eq _ (odd_isometry w), ht, map_one]
    have hnil := OddCharpoly.sq_sub_one_sq_eq_zero _ (odd_det w) ht hti
    exact Units.ext
      (MatrixAnisotropyBridge.laurent_sq_eq_one_of_sq_sub_one_sq_eq_zero _
        (odd_isometry w) hnil)
  · intro hs
    exact OddCharpoly.trace_one_of_sq_eq_one _ (odd_det w)
      (congrArg Units.val hs) (odd_ne_neg_one w)

private theorem commutes_with_generator {n : F}
    (hi : invertGenerators n = n⁻¹) (i : Bool)
    (hconj : invertGenerators (FreeGroup.of i * n * (FreeGroup.of i)⁻¹) =
      (FreeGroup.of i * n * (FreeGroup.of i)⁻¹)⁻¹) :
    MulAut.conj n (FreeGroup.of i) = FreeGroup.of i := by
  let a : F := FreeGroup.of i
  have ha : invertGenerators a = a⁻¹ := FreeGroup.lift_apply_of
  change invertGenerators (a * n * a⁻¹) = (a * n * a⁻¹)⁻¹ at hconj
  rw [map_mul, map_mul, map_inv, ha, hi, inv_inv, mul_inv_rev, mul_inv_rev, inv_inv] at hconj
  have h : a⁻¹ * n * a = a * n * a⁻¹ := by
    calc
      _ = (a⁻¹ * n⁻¹ * a)⁻¹ := by group
      _ = (a * (n⁻¹ * a⁻¹))⁻¹ := congrArg Inv.inv hconj
      _ = _ := by group
  have hsq : n * a^2 = a^2 * n := by
    calc
      _ = a * (a⁻¹ * n * a) * a := by rw [pow_two]; group
      _ = a * (a * n * a⁻¹) * a := by rw [h]
      _ = _ := by rw [pow_two]; group
  change MulAut.conj n a = a
  apply pow_left_injective (by decide : (2 : ℕ) ≠ 0)
  change (MulAut.conj n a)^2 = a^2
  rw [← map_pow, MulAut.conj_apply, hsq, mul_assoc, mul_inv_cancel, mul_one]

/-- A trace-one certificate gives a counterexample if its half-turn word is nontrivial. -/
theorem unfaithful_of_trace {w : F} (ht : (odd w).val.trace = 1)
    (hw : w * invertGenerators w ≠ 1) : ∃ b : Braid, b ≠ 1 ∧ rho b = 1 := by
  have hk := (trace_iff_kernel w).mp ht
  refine ⟨foldFree (w * invertGenerators w), ?_, hk⟩
  intro he
  exact hw (foldFree_injective (he.trans (map_one foldFree).symm))

/-- Faithfulness is equivalent to deciding trace one on all normalized matrices
of the form `folded w * swap`. -/
theorem faithful_iff_trace_one :
    Faithful ↔ ∀ w : F, (odd w).val.trace = 1 → w * invertGenerators w = 1 := by
  constructor
  · intro h w ht
    have hk := (trace_iff_kernel w).mp ht
    apply foldFree_injective
    exact (h (hk.trans (map_one rho).symm)).trans (map_one foldFree).symm
  · intro ht
    apply faithful_iff_free.mpr
    let f := rho.comp foldFree
    change Function.Injective f
    apply (MonoidHom.ker_eq_bot_iff f).mp
    apply bot_unique
    have hinv (x : F) (hx : f x = 1) : invertGenerators x = x⁻¹ := by
      apply mul_eq_one_iff_eq_inv'.mp
      apply ht x
      apply (trace_iff_kernel x).mpr
      apply (rho_eq_one_iff _).mpr
      have hf : folded x = 1 := (rho_eq_one_iff x).mp hx
      rw [map_mul, folded_invert, hf, mul_one, one_mul]
      exact swap_square
    intro n hn
    have hk : f n = 1 := hn
    have hgen : ∀ i : Bool, MulAut.conj n (FreeGroup.of i) = FreeGroup.of i := by
      intro i
      apply commutes_with_generator (hinv n hk)
      apply hinv
      rw [map_mul, map_mul, map_inv, hk, mul_one, mul_inv_cancel]
    have he : (MulAut.conj n).toMonoidHom = MonoidHom.id F :=
      FreeGroup.ext_hom _ _ hgen
    have hc : n ∈ Subgroup.center F := by
      apply Subgroup.mem_center_iff.mpr
      intro a
      have e : n * a * n⁻¹ = a := DFunLike.congr_fun he a
      calc
        _ = (n * a * n⁻¹) * n := by rw [e]
        _ = n * a := by group
    rwa [FreeGroup.center_eq_bot_of_nontrivial] at hc

end Burau4.HalfTurnTrace
