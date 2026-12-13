import Proofs.CompassCuspPair

/-! Faithfulness criteria using sixth-root labels and independently variable lengths. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

open Ray (Cmd width slots word program)

theorem flat_of_squares {l : List Cmd} (h : {k | Square (word k l)}.Infinite) :
    flat (l++l) := by
  apply flat_of_infinite (i := 0) (j := 1)
  apply h.mono
  intro k hk
  change Square (word k l) at hk
  change pencil (word k (l++l)) 0 1 = 0
  rw [Ray.word_append,pencil_append,← pow_two,hk.eq]
  simp [scalar]

def Tests (closed : Bool) (w : List Bool) : Prop :=
  Ray.Tests closed w ∧
  (∀ l : Runs, writeRuns l = w →
    ∀ N B i j, Shift N B i j → SameBox N B i j l →
      2*(l.length*(13*B)) < N →
      let u := program N i j l
      flat (if closed then u++u else u)) ∧
  ∀ l, expand l = w → large (width l + 1) l →
    ¬ apart (if closed then l++l else l)

theorem open_tests {w : List Bool} (hr : Ray.Tests false w) (hz : pencil w 0 0 = 0) :
    Tests false w := by
  refine ⟨hr,?_,?_⟩
  · rintro l rfl N B i j h hb hd
    exact flat_of_infinite (i := 0) (j := 0) (Ray.corner_family h hb hd hz)
  · rintro l rfl hl ha
    exact independent ha hl 0 0 hz

theorem closed_tests {w : List Bool} (hr : Ray.Tests true w)
    (hs : Square w) (ho : w.length % 2 = 1) : Tests true w := by
  refine ⟨hr,?_,?_⟩
  · rintro l rfl N B i j h hb hd
    exact flat_of_squares (Ray.square_family h hb hd hs ho)
  · rintro l rfl hl ha
    exact no_odd_square ha hl ho hs

theorem faithful_iff_open :
    Faithful ↔ ∀ k, 5 ≤ k → ∀ w ∈ openRuns k, Tests false w → pencil w 0 0 ≠ 0 := by
  rw [Ray.faithful_iff_open]
  exact ⟨fun h k hk w hw ht => h k hk w hw ht.1,
    fun h k hk w hw hr he => h k hk w hw (open_tests hr he) he⟩

theorem faithful_iff_closed :
    Faithful ↔ ∀ k, 10 ≤ k → k % 2 = 0 → ∀ w ∈ closedRuns k,
      (∀ r, w ~r r → Tests true r) → (pencil w).trace ≠ X^high w := by
  rw [Ray.faithful_iff_closed]
  refine ⟨fun h k hk he w hw ht => h k hk he w hw (fun r hr => (ht r hr).1),?_⟩
  intro h k hk he w hw ht hz
  obtain ⟨m,_,hm⟩ := hw.2.2.1
  have hc : Candidate w := hm.1.1.2.2.2.1
  have ho := hc.2.2.1
  have hs : Square w := ⟨hc.1,by omega,(trace_iff hc.1 ho).mp hz⟩
  apply h k hk he w hw _ hz
  intro r hr
  exact closed_tests (ht _ hr) (hs.rotate hr) (hr.perm.length_eq ▸ ho)


def lineTests (w : List Bool) :=
  returnTests w true ∧
  ∀ l, expand l = w → 0 < slots l → large (width l + 3) l →
    3 ≤ slots l ∧ pq l ∧ pq l.reverse ∧ clip l * OpenSlot.vec true = 0

theorem minimal_tests {w : List Bool} (h : OpenSlot.MinimalLine w) : lineTests w := by
  refine ⟨tests_of_return h.returns,?_⟩
  rintro l rfl hn hl
  obtain ⟨hp,hq⟩ := turns h hn hl
  exact ⟨three h hn hl,hp,hq,killed h hn hl⟩

theorem faithful_iff_minimal :
    Faithful ↔ ∀ q, 8 ≤ q → ∀ w ∈ Nine.lines q, lineTests w →
      link w ≠ OpenSlot.predictedLink w := by
  constructor
  · intro hf q hq w hw ht
    exact faithful_iff_lines.mp hf q hq w hw ht.1
  · intro h
    by_contra hf
    obtain ⟨w,hw⟩ := OpenSlot.minimalLine_of_not_faithful hf
    have hp : link w = phase w (OpenSlot.scanShift w) * disc :=
      (OpenSlot.carries_iff_predicted _).mp hw.returns
    exact h _ (Nine.eight hw) w ⟨hw.tests,Nine.cost_return hw.returns hp⟩ (minimal_tests hw) hp
end
end Burau4.Compass.Cusp
