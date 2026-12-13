import Proofs.TurnScan
import Proofs.TurnMaxima

/-! Combine the two-sided comparisons with the scalar cut equations. -/
namespace Burau4.TurnCollection
open Interior

def Four.Necessary (l : List (List ℤ)) [NeZero l.length] : Prop :=
  ∀ p, (∀ j k, Four.Compatible l p j k) ∧ 2 < (Four.breaks l p).card ∧
    ∀ r, 2 < (Four.candidates l p r).card

theorem Interior.Cycle.necessary {l : List (List ℤ)} [NeZero l.length] (hc : Cycle l) :
    Four.Necessary l :=
  fun p => ⟨Four.compatible l hc.reduced hc.closed p,
    Four.three_breaks l p hc.reduced hc.closed,
    fun r => Four.three_candidates l p r hc.reduced hc.closed⟩

private instance (l : List (List ℤ)) [NeZero l.length] : NeZero (l.map mirror).length :=
  ⟨by simpa using NeZero.ne l.length⟩

theorem faithful_iff_four :
    Faithful ↔ ∀ (l : List (List ℤ)) [NeZero l.length], Reduced l →
      admissible l = true → Windows.allSplits l = true → threeRuns l = true →
      (∀ a, Peak.feasible l a = true → 2 < (Peak.starts a).card) →
      allCuts l = true → scans l = true → scans (l.map mirror) = true →
      (l.length = 10 → (∃ i j, i ≠ j ∧ singletonTie l i ∧ singletonTie l j) ∧
        three (fun i => decide (Peak.delta l i ≤ 0)) ∧
        three (fun i => decide (0 ≤ Peak.delta l i))) →
      Four.Necessary l → Four.Necessary (l.map mirror) → matrixPath l ≠ 1 := by
  rw [faithful_iff_scans]
  refine ⟨fun h l _ hr ha hw ht hp hi hf hb h10 _ _ => h l hr ha hw ht hp hi hf hb h10,?_⟩
  intro h l _ hr ha hw ht hp hi hf hb h10 he
  have hc : Cycle l := ⟨hr,he⟩
  exact h l hr ha hw ht hp hi hf hb h10 hc.necessary hc.mirror.necessary he

end Burau4.TurnCollection
