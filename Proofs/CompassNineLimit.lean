import Proofs.CompassNineGaps

/-! The leading term test excludes every member of this family,
even though the whole value and derivative at the cube root agree. -/
namespace Burau4.Compass.Nine
noncomputable section

def pattern : Runs :=
  [(true,5),(false,3),(true,3),(false,3),(true,3),(false,3),
   (true,2),(false,1),(true,1),(false,1),(true,1),(false,1)]

theorem in_pattern (k : ℕ) : Extends pattern (sample k) := by
  apply Extends.trans _ (sample_ext k)
  exact .cons _ 5 0 (.cons _ 3 0 (.cons _ 3 0 (.cons _ 3 1
    (.cons _ 3 0 (.cons _ 3 1 (.self _))))))

theorem exclude_pattern {l : Runs} (h : Extends pattern l) : ¬ Square (writeRuns l) :=
  excludes (by simp [pattern,clean]) h

theorem no_sample (k : ℕ) : ¬ Square (writeRuns (sample k)) :=
  exclude_pattern (in_pattern k)

theorem limitation (k : ℕ) :
    let w := writeRuns (sample k)
    w.length = 39 + 12*k ∧ joint w ∧ pencil w ^ 2 ≠ scalar (high w * 2) := by
  have ht := (joint_iff _).mp (sample_linear k)
  exact ⟨sample_size k,ht,fun h => no_sample k ⟨ht.1,by rw [sample_size]; omega,h⟩⟩

end
end Burau4.Compass.Nine
