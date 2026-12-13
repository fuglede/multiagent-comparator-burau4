import Proofs.CompassSlotRelation
import Proofs.CompassFourMinority

/-! A return to a single line is equivalent to failure of faithfulness.
We can require Q at each end of the word. -/
namespace Burau4.Compass.OpenSlot
noncomputable section

private theorem double_q {w : List Bool} (hz : pencil w 0 0 = 0) :
    ∃ r, Square (false :: (r ++ [false])) := by
  have hs := (loop_square_iff w).mpr hz
  have hc : 2 ≤ (loop w).count true := by simp [loop]; omega
  obtain ⟨n,r,hn,hr⟩ := hs.required_q hc
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  let t := List.replicate k false ++ true :: r
  have he : Square ([true,false] ++ (false :: t)) := by
    simpa [t,List.replicate_add] using hs.rotate hr
  exact ⟨t++[true],by simpa using he.rotate List.isRotated_append⟩

theorem faithful_iff_line :
    Faithful ↔ ∀ m : List Bool, ¬ Carries (false :: (m ++ [false])) true := by
  refine ⟨fun hf _ h => h.unfaithful (.inr (by simp)) hf,fun ht => faithful_iff_corner.mpr ?_⟩
  intro w hz
  obtain ⟨r,hr⟩ := double_q hz
  let v := false :: (r ++ [false])
  have he : pencil (v++v) = scalar (high v*2) := by
    rw [pencil_append,← pow_two]
    exact hr.eq
  apply ht ((r ++ [false]) ++ (false :: r))
  simpa [v] using carries_scalar he

theorem faithful_iff_no_flat :
    Faithful ↔ ∀ m r d, (d = false ∨ false ∈ m) → ¬ Flat m r d := by
  refine ⟨fun hf _ _ _ hg h => h.carries.unfaithful hg hf,fun h => faithful_iff_line.mpr ?_⟩
  exact fun m hm => h _ [] true (.inr (by simp)) (hm.flat [])

end
end Burau4.Compass.OpenSlot
