import Proofs.CompassMatchFour

/-! Strengthened unbounded criterion with simultaneous restrictions for every triple of disjoint constant blocks. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

open OpenSlot (MinimalLine)

def lineTests (l : List Bool) :=
  Cusp.lineTests l ∧
  (∀ t, Cusp.expand t = l → 0 < Ray.slots t → Cusp.large (Ray.width t + 21) t →
    4 ≤ Ray.slots t) ∧
  (∀ u v w z d e f a b c, l = triple u v w z d e f a b c →
    let n := u.length + v.length + w.length + z.length
    min a (min b c) ≤ n+34 ∧ a+b+c ≤ 7*n+168) ∧
  ∀ (f : Frame) a b c, l = f.word a b c → 0 < b → 0 < c →
    min (6*a) (min (6*b) (6*c)) ≤ f.outer+14 ∧ f.live ∧ ¬ f.paired

theorem minimal_tests {l : List Bool} (h : MinimalLine l) : lineTests l := by
  refine ⟨Cusp.minimal_tests h,?_,?_,?_⟩
  · rintro t rfl hn hl
    exact four h hn hl
  · rintro u v w z d e f a b c rfl
    exact ⟨triple_min h,triple_sum h⟩
  · rintro f a b c rfl hb hc
    have ht := Frame.live_of_minimal h hb hc
    refine ⟨Frame.limit h,ht,?_⟩
    rintro (⟨hz,_⟩|⟨_,hw⟩)
    · apply ht false
      rw [Frame.right,OpenSlot.rightSide,(sends_iff _ _ _).mp hz,mul_zero,mul_zero]
    · exact Frame.gap h hb hc ((sends_iff _ _ _).mp hw)

theorem faithful_iff_lines :
    Faithful ↔ ∀ q, 8 ≤ q → ∀ w ∈ Nine.lines q, lineTests w →
      link w ≠ OpenSlot.predictedLink w := by
  constructor
  · intro hf q hq w hw ht
    exact Cusp.faithful_iff_minimal.mp hf q hq w hw ht.1
  · intro h
    by_contra hf
    obtain ⟨w,hw⟩ := OpenSlot.minimalLine_of_not_faithful hf
    have hp : link w = phase w (OpenSlot.scanShift w) * disc :=
      (OpenSlot.carries_iff_predicted _).mp hw.returns
    exact h _ (Nine.eight hw) w ⟨hw.tests,Nine.cost_return hw.returns hp⟩ (minimal_tests hw) hp

end
end Burau4.Compass.Match
