import Proofs.CompassPivotMinimum

/-! Pivot restrictions for minimal returns. The family of programs can be chosen independently for each word. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section


def stable (w : List Bool) (l : List Op) :=
  let v := play l w
  let q := v.count false
  let a := OpenSlot.scanShift w
  w.count false ≤ q ∧ (q = w.count false → w.length ≤ v.length ∧
    (v.length = w.length → budget v ∧ v ∈ Nine.lines q ∧ Match.lineTests v)) ∧
  19 ≤ v.length ∧ w.count false ≤ a+q ∧ a ≤ w.count false + v.count true ∧
  3*(a+2*q) ≤ q^2 + 3*w.count false ∧ Cusp.returnTests v true

theorem First.mem {w : List Bool} (h : First w) : w ∈ Nine.lines (w.count false) :=
  ⟨h.toMinimalLine.tests,Nine.cost_return h.returns
    ((OpenSlot.carries_iff_predicted _).mp h.returns)⟩

theorem First.stable {w : List Bool} (h : First w) (l : List Op) : Pivot.stable w l := by
  have hs := play_share l w
  have hp : link w = phase w (OpenSlot.scanShift w) * disc :=
    (OpenSlot.carries_iff_predicted _).mp h.returns
  obtain ⟨_,hl,ha,hb,hc⟩ := shift_limits hp h.hasQ l
  obtain ⟨hq,he⟩ := h.order hs
  refine ⟨hq,?_,hl,ha,hb,hc,Cusp.tests_of_return (hs.returns.mp h.returns)⟩
  intro hn
  refine ⟨he hn,fun ht => ?_⟩
  have hv := h.tie hs hn ht
  exact ⟨hv.budget,hv.mem,Match.minimal_tests hv.toMinimalLine⟩

def lineTests (w : List Bool) (programs : Set (List Op)) :=
  Match.lineTests w ∧ budget w ∧ ∀ l ∈ programs, stable w l

theorem faithful_iff_lines (programs : List Bool → Set (List Op)) :
    Faithful ↔ ∀ q, 8 ≤ q → ∀ w ∈ Nine.lines q, lineTests w (programs w) →
      link w ≠ OpenSlot.predictedLink w := by
  refine ⟨fun h q hq w hw _ => Nine.faithful_iff_lines.mp h q hq w hw,fun h => ?_⟩
  by_contra hf
  obtain ⟨w,hw⟩ := first_of_not_faithful hf
  exact h _ (Nine.eight hw.toMinimalLine) w hw.mem
    ⟨Match.minimal_tests hw.toMinimalLine,hw.budget,fun l _ => hw.stable l⟩
    ((OpenSlot.carries_iff_predicted _).mp hw.returns)

end
end Burau4.Compass.Pivot
