import Proofs.TurnLinks
import Proofs.TurnScan

/-! Six four-way ties, each resolved by the second coefficients.
The checks of the older tests are diagnostics. -/
namespace Burau4.TurnCollection.Four
open Interior

def terraces : List (List ℤ) :=
  [[0,1],[0],[1],[0],[2],[0],[1],[0],[2],[0],[1],[0],[2],[0],[1],[0],
   [1,0],[0],[0],[0],[1],[0],[0],[0],[1],[0],[0],[0],[1],[0],[0],[0]]

private instance : NeZero terraces.length := ⟨by decide⟩

def offsets : Fin terraces.length → ℤ :=
  ![0,0,0,-1,-1,0,0,-1,-1,0,0,-1,-1,0,0,0,
    0,0,0,-1,-1,0,0,-1,-1,0,0,-1,-1,0,0,0]

#guard Windows.allSplits terraces
#guard allCuts terraces
#guard scans terraces
#guard scans (terraces.map mirror)

theorem terraces_excluded :
    Reduced terraces ∧ admissible terraces = true ∧ threeRuns terraces = true ∧
    (Finset.univ.filter fun i => (atCut terraces offsets i).level 0).card = 6 ∧
    (breaks terraces offsets).card = 0 ∧ matrixPath terraces ≠ 1 := by
  have hr : Reduced terraces := by simp [Reduced,terraces]
  have hb : (breaks terraces offsets).card = 0 := by decide +kernel
  refine ⟨hr,by decide +kernel,by decide +kernel,by decide +kernel,hb,?_⟩
  intro he
  have := three_breaks terraces offsets hr he
  omega

open Peak
open scoped Fin.NatCast

private theorem between {n : ℕ} [NeZero n] {a : Fin n → Bool} (i : Fin n)
    (d : ℕ) (h : a i = false) (k : a (i + d) = true) :
    ∃ t : ℕ, 0 < t ∧ t ≤ d ∧ i + t ∈ starts a := by
  induction d with
  | zero => simp [h] at k
  | succ d ih =>
    cases he : a (i + d) with
    | true =>
      obtain ⟨t,ht,hd,hm⟩ := ih he
      exact ⟨t,ht,by omega,hm⟩
    | false =>
      refine ⟨d+1,by omega,le_rfl,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,k⟩⟩
      simpa only [Nat.cast_succ,← add_assoc,add_sub_cancel_right] using he

private def first : Fin 6 → Fin terraces.length := ![4,8,12,20,24,28]
private def span : Fin 6 → ℕ := ![2,2,6,2,2,6]

/-- Every feasible sign assignment has at least six starts. -/
theorem terraces_starts (a : Fin terraces.length → Bool)
    (ha : feasible terraces a = true) : 6 ≤ (starts a).card := by
  have hp : ∀ i, (info terraces (first i+1)).H ≤ delta terraces (first i) ∧
      delta terraces (first i+span i) + (info terraces (first i+span i+1)).L ≤ 0 := by
    decide +kernel
  simp only [feasible,Bool.and_eq_true,decide_eq_true_eq] at ha
  have hs (i : Fin 6) : ∃ t : ℕ, 0 < t ∧ t ≤ span i ∧ first i + t ∈ starts a := by
    obtain ⟨u,v⟩ := hp i
    apply between
    · have h := ha.1.1 (first i)
      by_contra! e
      simp [Peak.lower,Peak.upper,e] at h
      omega
    · have h := ha.1.1 (first i+span i)
      by_contra! e
      simp [Peak.lower,Peak.upper,e] at h
      omega
  choose t ht hl hm using hs
  have sep : ∀ (i j : Fin 6) (x y : Fin 7), 0 < x.val → x.val ≤ span i →
      0 < y.val → y.val ≤ span j → first i + x.val = first j + y.val → i = j := by
    decide +kernel
  have hspan : ∀ i, span i < 7 := by decide
  have hi : Function.Injective (fun i => first i + t i) := by
    intro i j e
    exact sep i j ⟨t i,(hl i).trans_lt (hspan i)⟩ ⟨t j,(hl j).trans_lt (hspan j)⟩
      (ht i) (hl i) (ht j) (hl j) e
  simpa using Finset.card_le_card_of_injOn (s := Finset.univ) (t := starts a)
    _ (fun i _ => hm i) hi.injOn

end Burau4.TurnCollection.Four
