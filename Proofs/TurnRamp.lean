import Proofs.TurnOffsets

/-! Two examples for the maximum principle. The all-split
checks use the Lean evaluator only as diagnostics. Nonidentity is proved
directly from the combinatorial conditions in the kernel. -/
namespace Burau4.TurnCollection.Ramp
open Peak

private def up : List (List ℤ) := [[0],[0],[1],[0],[2],[0],[3],[0],[4],[0]]
private def down : List (List ℤ) := [[5],[0],[4],[0],[3],[0],[2],[0],[1],[0,1]]
def sample := (up ++ down) ++ (up ++ down)

#guard Windows.allSplits sample

theorem excluded : Reduced sample ∧ admissible sample = true ∧ threeRuns sample = false ∧
    matrixPath sample ≠ 1 := by
  have hr : Reduced sample := by simp [Reduced,sample,up,down]
  have ht : threeRuns sample = false := by decide +kernel
  exact ⟨hr,by decide +kernel,ht,fun h => Bool.false_ne_true
    (ht.symm.trans (threeRuns_of_identity hr (by decide) h))⟩

private def rise : List (List ℤ) :=
  [[0],[0],[1],[1],[2,3,2],[0],[3],[0],[4],[0],[5],[0],[6],[0]]
private def fall : List (List ℤ) :=
  [[7],[0],[6],[0],[5],[0],[4],[0],[3],[0],[2],[0],[1],[0,1]]
def shifted := (rise ++ fall) ++ (rise ++ fall)

private instance : NeZero shifted.length := ⟨by decide⟩

def signs (i : Fin shifted.length) : Bool := decide (i.val % 28 < 14)

#guard Windows.allSplits shifted

theorem shifted_excluded :
    Reduced shifted ∧ admissible shifted = true ∧ threeRuns shifted = true ∧
    feasible shifted signs = true ∧ (starts signs).card = 2 ∧ matrixPath shifted ≠ 1 := by
  have hr : Reduced shifted := by simp [Reduced,shifted,rise,fall]
  have hf : feasible shifted signs = true := by decide +kernel
  have hn : (starts signs).card = 2 := by decide +kernel
  refine ⟨hr,by decide +kernel,by decide +kernel,hf,hn,?_⟩
  intro he
  have := feasible_runs shifted signs hr he hf
  omega

end Burau4.TurnCollection.Ramp
