import Proofs.CompassRunCount

/-! Two finite families indexed by run count, one using the
closed trace criterion and one using the open corner criterion. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def closedRuns (k : ℕ) : Set (List Bool) :=
  {w | changes w = k ∧ w.length ≤ k * runBound k ∧
    (∃ m, 8 ≤ m ∧ w ∈ reduced m) ∧ 8 ≤ matched w ∧
    (∀ i, 5 + 2*losses i w ≤ touches i w) ∧
    (∀ arcs : List (List Bool), w ~r arcs.flatten → 8 ≤ arcBudget arcs) ∧
    (w.count false = 8 → w.length + 6*badPairs w = 55 ∧
      ∃ r, w ~r true::false::false::true::r)}

def openRuns (k : ℕ) : Set (List Bool) :=
  {w | internalChanges w + 1 = k ∧ w.length ≤ k * runBound k ∧
    3 ≤ minority w ∧ Remaining w ∧
    ∀ arcs : List (List Bool), w = arcs.flatten → 4 ≤ arcBudget arcs}

theorem closedRuns_finite (k : ℕ) : (closedRuns k).Finite :=
  finite_by_length (k * runBound k) (fun _ hw => hw.2.1)

theorem openRuns_finite (k : ℕ) : (openRuns k).Finite :=
  finite_by_length (k * runBound k) (fun _ hw => hw.2.1)

theorem faithful_iff_closedRuns :
    Faithful ↔ ∀ k, 10 ≤ k → k % 2 = 0 →
      ∀ w ∈ closedRuns k, (pencil w).trace ≠ X^high w := by
  constructor
  · intro h k _ _ w hw
    obtain ⟨m,_,hm⟩ := hw.2.2.1
    exact faithful_iff_slots.mp h m w hm
  intro ht
  by_contra hf
  obtain ⟨m,w,hw,hs,hm⟩ := minimal_witness hf
  have hc : Candidate w := hw.1.1.2.2.2.1
  have ho := hc.2.2.1
  have hq : 8 ≤ m := by rw [← hw.1.1.1]; have := hs.eight ho; omega
  apply ht _ (hs.ten_changes ho) (changes_even w) w _ ((trace_iff hs.closed ho).mpr hs.eq)
  exact ⟨rfl,hm.by_changes hs ho,⟨m,hq,hw⟩,hs.eight_pairs ho,hs.incidence ho,
    hs.partition ho,fun e => ⟨hs.eight_length ho e,hs.double_q ho e⟩⟩

theorem faithful_iff_openRuns :
    Faithful ↔ ∀ k, 5 ≤ k → ∀ w ∈ openRuns k, pencil w 0 0 ≠ 0 := by
  refine ⟨fun h _ _ w _ => corner_ne h w,fun ht => ?_⟩
  by_contra hf
  rw [faithful_iff_corner] at hf
  push Not at hf
  obtain ⟨l,hl⟩ := hf
  have he : ∃ n, ∃ w : List Bool, pencil w 0 0 = 0 ∧ w.length = n := ⟨_,l,hl,rfl⟩
  classical
  obtain ⟨w,hw,hn⟩ := Nat.find_spec he
  have hm : ShortestCorner w := by
    intro r hr
    rw [hn]
    exact Nat.find_min' he ⟨r,hr,rfl⟩
  exact ht _ (Nat.succ_le_succ (corner_four_changes hw)) w
    ⟨rfl,hm.by_changes hw,corner_three hw,remaining hw,corner_partition hw⟩ hw

end
end Burau4.Compass
