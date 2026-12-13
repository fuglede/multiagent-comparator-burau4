import Proofs.TurnScan

/-! A cut where both leading comparisons cancel but the second
coefficients cannot agree. The all-cuts diagnostics are separate
from the proof at the selected cut. -/
namespace Burau4.TurnCollection.Interior

def ridge : List (List ℤ) :=
  [[0,1],[0],[1],[0],[2],[-1],[3],[-1],[4],[-2],[5],[-2],
   [6,5],[-3],[5],[-3],[4],[-2],[3],[-2],[2],[-1],[1],[-1]]

#guard Windows.allSplits ridge
#guard allCuts ridge

private def p := ridge.tail.drop 15
private def q := backwards (ridge.tail.take 15)

theorem ridge_split :
    recover (sites p) = some initial ∧
    recover (sites q) = some ⟨0,1,1,some (-1),true⟩ ∧
    Meets [-3] [4] [-2] initial ∧ Meets [4] [-3] [5] ⟨0,1,1,some (-1),true⟩ ∧
    comparePaths p q = false := by
  unfold Meets
  decide +kernel

theorem ridge_excluded :
    Reduced ridge ∧ admissible ridge = true ∧ threeRuns ridge = true ∧ matrixPath ridge ≠ 1 := by
  have hr : Reduced ridge := by simp [Reduced,ridge]
  refine ⟨hr,by decide +kernel,by decide +kernel,?_⟩
  intro he
  have ht : Cycle ([0,1]::ridge.tail) := ⟨hr,he⟩
  exact Bool.noConfusion (ridge_split.2.2.2.2.symm.trans (ht.pair_at 15))

end Burau4.TurnCollection.Interior
