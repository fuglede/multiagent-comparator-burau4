import Proofs.CompassPartitions

/-! A zero of the upper left entry supplies a retraced square.
Use the same partition on the path and its retracing. -/
namespace Burau4.Compass
noncomputable section

theorem minority_back (w : List Bool) : minority (back w) = minority w := by
  have := counts w
  have := count_back w
  have hb := counts (back w)
  rw [show (back w).length = w.length by simp [back]] at hb
  unfold minority
  omega

theorem matching_retrace (b : Bits) (arcs : List (List Bool)) :
    matching b (back arcs.flatten) ≤ arcBudget arcs := by
  induction arcs generalizing b with
  | nil => exact le_rfl
  | cons l arcs ih =>
    rw [List.flatten_cons,show back (l++arcs.flatten) = back arcs.flatten ++ back l by
        simp [back],matching_append]
    have he := matching_cap (carry b (back arcs.flatten)) (back l)
    rw [minority_back] at he
    rw [Nat.add_comm]
    exact Nat.add_le_add he (ih b)

theorem corner_partition {w : List Bool} (h : pencil w 0 0 = 0)
    (arcs : List (List Bool)) (ha : w = arcs.flatten) : 4 ≤ arcBudget arcs := by
  subst w
  have he := ((loop_square_iff _).mpr h).eight_pairs (by rw [loop_length]; omega)
  let b := cyclicBits (arcs.flatten ++ back arcs.flatten ++ [true,true,true])
  let c := carry b arcs.flatten
  let d := carry b (arcs.flatten ++ back arcs.flatten)
  unfold matched loop at he
  rw [matching_append,matching_append] at he
  have ht : matching d [true,true,true] ≤ 1 := matching_cap d _
  have := matching_flatten b arcs
  have := matching_retrace c arcs
  unfold d c b at *
  omega

theorem corner_three {w : List Bool} (h : pencil w 0 0 = 0) : 3 ≤ minority w := by
  have he := corner_partition h [w] (by simp)
  simp [arcBudget] at he
  omega

theorem corner_cut {l r : List Bool} (h : pencil (l++r) 0 0 = 0) :
    2 ≤ minority l + minority r := by
  have he := corner_partition h [l,r] (by simp)
  simp [arcBudget] at he
  omega

end
end Burau4.Compass
