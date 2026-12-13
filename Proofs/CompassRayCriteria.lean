import Proofs.CompassRayExample

/-! Shortest-witness criteria including all periodic deletions
and all admissible four-axis tests. -/
namespace Burau4.Compass.Ray
open Polynomial
noncomputable section

def Tests (closed : Bool) (w : List Bool) : Prop :=
  ∀ l : Runs, writeRuns l = w →
    (∀ k, ResidueTest ((if closed then 6 else 3)*k) 2 l) ∧
    ∀ N B i j, Shift N B i j → SameBox N B i j l →
      2*(l.length*(13*B)) < N →
      let u := program N i j l
      flat (if closed then u++u else u)

theorem open_tests {w : List Bool} (hm : ShortestCorner w) (hz : pencil w 0 0 = 0) :
    Tests false w := by
  rintro l rfl
  exact ⟨corner_test hm hz,fun _ _ _ _ h hb hd => corner_shift h hb hd hz⟩

theorem closed_tests {w : List Bool} (hm : Shortest w)
    (hs : Square w) (ho : w.length % 2 = 1) : Tests true w := by
  rintro l rfl
  exact ⟨square_test hm hs ho,fun _ _ _ _ h hb hd => square_shift h hb hd hs ho⟩

theorem faithful_iff_closed :
    Faithful ↔ ∀ k, 10 ≤ k → k % 2 = 0 → ∀ w ∈ closedRuns k,
      (∀ r, w ~r r → Tests true r) → (pencil w).trace ≠ X^high w := by
  refine ⟨fun h k hk he w hw _ => faithful_iff_closedRuns.mp h k hk he w hw,fun ht => ?_⟩
  by_contra hf
  obtain ⟨m,w,hw,hs,hm⟩ := minimal_witness hf
  have hc : Candidate w := hw.1.1.2.2.2.1
  have ho := hc.2.2.1
  have hq : 8 ≤ m := by rw [← hw.1.1.1]; have := hs.eight ho; omega
  have hmem : w ∈ closedRuns (changes w) :=
    ⟨rfl,hm.by_changes hs ho,⟨m,hq,hw⟩,hs.eight_pairs ho,hs.incidence ho,
      hs.partition ho,fun e => ⟨hs.eight_length ho e,hs.double_q ho e⟩⟩
  apply ht _ (hs.ten_changes ho) (changes_even w) w hmem _ ((trace_iff hs.closed ho).mpr hs.eq)
  intro r hr
  have he := hr.perm.length_eq
  exact closed_tests (fun l h hi => by rw [← he]; exact hm l h hi) (hs.rotate hr) (he ▸ ho)

theorem faithful_iff_open :
    Faithful ↔ ∀ k, 5 ≤ k → ∀ w ∈ openRuns k, Tests false w → pencil w 0 0 ≠ 0 := by
  refine ⟨fun h _ _ w _ _ => corner_ne h w,fun ht => ?_⟩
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
    ⟨rfl,hm.by_changes hw,corner_three hw,remaining hw,corner_partition hw⟩ (open_tests hm hw) hw

end
end Burau4.Compass.Ray
