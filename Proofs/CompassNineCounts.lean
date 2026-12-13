import Proofs.CompassNineCut

/-! Assign each step to the unique start taken to its distinguished
point by the suffix. Count assignments of each type separately. -/
namespace Burau4.Compass.Nine
noncomputable section

def tally (i : I) (d : Bool) : List Bool → ℕ
  | [] => 0
  | b::w => (if b = d ∧ finish i w = point d then 1 else 0) + tally i d w

theorem tally_sum (w : List Bool) (d : Bool) : ∑ i, tally i d w = w.count d := by
  induction w with
  | nil => simp [tally]
  | cons b w ih =>
    obtain ⟨j,hj⟩ := (exit_bijective w).surjective (point d)
    have he (i : I) : finish i w = point d ↔ i = j := by
      rw [← hj]
      exact (exit_bijective w).injective.eq_iff
    by_cases h : b = d
    · simp [tally,Finset.sum_add_distrib,he,h,ih,add_comm]
    · simp [tally,h,ih]

theorem tally_append (i : I) (d : Bool) (l r : List Bool) :
    tally i d (l++r) = tally (finish i r) d l + tally i d r := by
  induction l with
  | nil => simp [tally]
  | cons b l ih => simp only [List.cons_append,tally,(scan_append _ _ _).1,ih,add_assoc]

theorem error_eq (x : Color) (w : List Bool) :
    errors x w = ∑ i, ((if x i then tally i true w else tally i false w) : ℕ) := by
  induction w with
  | nil => simp [errors,tally]
  | cons d w ih =>
    obtain ⟨j,hj⟩ := (exit_bijective w).surjective (point d)
    have he (i : I) : finish i w = point d ↔ i = j := by
      rw [← hj]
      exact (exit_bijective w).injective.eq_iff
    have hu (i : I) : (if x i then tally i true (d::w) else tally i false (d::w)) =
        (if i = j then (x i == d).toNat else 0) +
        (if x i then tally i true w else tally i false w) := by
      cases d <;> cases x i <;> simp [tally,he]
    rw [errors,ih]
    simp only [hu,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Nat.cast_add]
    have ht := carried x w j
    rw [(he j).mpr rfl] at ht
    cases d <;> simp [point] at ht <;> cases hx : x j <;> simp [errorAt,ht,flag,hx]

end
end Burau4.Compass.Nine
