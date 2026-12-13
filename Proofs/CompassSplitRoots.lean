import Proofs.CompassSplitTrace

/-! The alternatives for a pair of run lengths. Two distinct roots
determine each other's indices. A third forces a constant trace for
the entire family of redistributions. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

variable {l r : List Bool} {s : ℕ} {u v w : ℤ[X]}

theorem SplitEquation.sum (hu : SplitEquation l r s u) (hv : SplitEquation l r s v)
    (hne : u ≠ v) : targetTrace l r s = mixed l r * (u+v) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  unfold SplitEquation at *
  linear_combination hv - hu

theorem SplitEquation.product (hu : SplitEquation l r s u) (hv : SplitEquation l r s v)
    (hne : u ≠ v) : mixed r l * scale6 s = mixed l r * (u*v) := by
  have he := hu.sum hv hne
  unfold SplitEquation at *
  linear_combination hu + u * he

theorem SplitEquation.third (hu : SplitEquation l r s u) (hv : SplitEquation l r s v)
    (hw : SplitEquation l r s w) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    mixed l r = 0 ∧ mixed r l = 0 ∧ targetTrace l r s = 0 := by
  have he := hu.sum hv huv
  have hf := hu.sum hw huw
  have hm : mixed l r = 0 := by
    by_contra hn
    exact hvw (add_left_cancel (mul_left_cancel₀ hn (he.symm.trans hf)))
  have hp := hu.product hv huv
  rw [hm,zero_mul] at hp he
  exact ⟨hm,(mul_eq_zero.mp hp).resolve_right (scale6_ne _),he⟩

theorem SplitEquation.index_sum {i j : ℕ} (hi : SplitEquation l r s (scale6 i))
    (hj : SplitEquation l r s (scale6 j)) (hne : i ≠ j) (hm : mixed l r ≠ 0) :
    (mixed r l).natTrailingDegree + 6*s = (mixed l r).natTrailingDegree + 6*(i+j) := by
  have hp := hi.product hj (scale6_inj.ne hne)
  rw [← scale6_add] at hp
  have hn : mixed r l ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hp
    exact mul_ne_zero hm (scale6_ne _) hp.symm
  have he := congrArg natTrailingDegree hp
  rw [natTrailingDegree_mul hn (scale6_ne _),natTrailingDegree_mul hm (scale6_ne _)] at he
  simpa only [scale6,natTrailingDegree_X_pow] using he

theorem split_flat (h : mixed l r = 0 ∧ mixed r l = 0 ∧ targetTrace l r s = 0)
    (hc : Closed (l++r)) (ho : (l++r).length % 2 = 1)
    (i j : ℕ) (he : i+j = s) : Square (splitWord l r i j) := by
  rw [split_iff hc ho,he]
  simp [SplitEquation,h.1,h.2.1,h.2.2]

end
end Burau4.Compass
