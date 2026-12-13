import Proofs.CompassOpenThree
import Proofs.CompassOpenTurns

/-! Three Q's would leave space for only one nonempty P gap
before the last Q, contradicting the direction-change bound. -/
namespace Burau4.Compass
noncomputable section

private theorem all_p {w : List Bool} (h : w.count false = 0) :
    w = List.replicate w.length true := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    cases d
    · simp at h
    · rw [List.length_cons,List.replicate_succ]
      exact congrArg (true :: ·) (ih (by simpa using h))

theorem corner_four_q {w : List Bool} (hz : pencil w 0 0 = 0) : 4 ≤ w.count false := by
  have hm := corner_three hz
  unfold minority at hm
  by_contra! h
  have hq : w.count false = 3 := by omega
  have he := corner_four_changes hz
  obtain ⟨hl,hd⟩ := three_descending hz hq
  obtain ⟨a,r,rfl,ha,hr⟩ := hd.peel
  obtain ⟨b,s,rfl,hb,hs⟩ := hr.peel
  obtain ⟨c,t,rfl,hc,_⟩ := hs.peel
  simp [List.count_replicate] at hq
  simp only [List.length_append,List.length_cons,List.length_replicate] at hl
  rw [all_p hq] at he
  have hh : (a,b,c,t.length) = (6,0,0,2) ∨ (a,b,c,t.length) = (0,6,0,2) ∨
      (a,b,c,t.length) = (0,0,6,2) ∨ (a,b,c,t.length) = (0,0,0,8) := by
    simp only [Prod.mk.injEq]
    omega
  generalize t.length = n at he hh
  rcases hh with hh|hh|hh|hh <;> simp only [Prod.mk.injEq] at hh <;>
    rcases hh with ⟨rfl,rfl,rfl,rfl⟩ <;> exact absurd he (by decide)

theorem corner_four_minority {w : List Bool} (hz : pencil w 0 0 = 0) :
    4 ≤ minority w := by
  have ht := corner_four_q ((flip_corner w).mpr hz)
  rw [(flip_counts _).1] at ht
  exact le_min (corner_four_q hz) ht

end
end Burau4.Compass
