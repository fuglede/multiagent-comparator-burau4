import Proofs.TurnMaxima
import Proofs.TurnScan

/-! With two larger excursions four direct propagation failures
remain. Priorities leave just two possible maxima. -/
namespace Burau4.TurnCollection.Four
open Interior

def uneven : List (List ℤ) :=
  [[0,1],[0],[1],[0],[3],[0],[1],[0],[2],[0],[1],[0],[2],[0],[1],[0],[2],[0],[1],[0],
   [1,0],[0],[0],[0],[3],[0],[0],[0],[1],[0],[0],[0],[1],[0],[0],[0],[1],[0],[0],[0]]

private instance : NeZero uneven.length := ⟨by decide⟩

def levels : Fin uneven.length → ℤ :=
  ![0,0,0,0,0,0,0,-1,-1,0,0,-1,-1,0,0,-1,-1,0,0,0,
    0,0,0,0,0,0,0,-1,-1,0,0,-1,-1,0,0,-1,-1,0,0,0]

def priority (i : Fin uneven.length) : ℤ := ((i.val + 37) % 40 : ℕ)

#guard Windows.allSplits uneven
#guard allCuts uneven
#guard scans uneven
#guard scans (uneven.map mirror)

theorem uneven_excluded :
    Reduced uneven ∧ admissible uneven = true ∧ threeRuns uneven = true ∧
    (breaks uneven levels).card = 4 ∧ (candidates uneven levels priority).card = 2 ∧
    matrixPath uneven ≠ 1 := by
  have hr : Reduced uneven := by simp [Reduced,uneven]
  have hc : (candidates uneven levels priority).card = 2 := by decide +kernel
  refine ⟨hr,by decide +kernel,by decide +kernel,by decide +kernel,hc,?_⟩
  intro he
  have := three_candidates uneven levels priority hr he
  omega

end Burau4.TurnCollection.Four
