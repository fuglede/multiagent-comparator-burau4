import Proofs.CompassCuspTransport

/-! Both endpoints of a shortened return must have a collision of sixth-root labels. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

open Ray (Cmd width slots)
open OpenSlot (Carries)

variable {l : List Cmd} {d : Bool}

theorem collides (h : Carries (expand l) d) (hn : 0 < slots l) (hl : large (width l + 3) l) :
    ¬ apart (.grow true 1 :: l) ∧ ¬ apart (l ++ [.grow d 1]) := by
  have he := congrArg spec (clip_intertwine h hl)
  rw [map_mul,map_mul] at he
  have hs : spec projector * spec projector = 0 := by
    rw [show projector = OpenSlot.axis true from rfl,spec_axis]
    exact (Orbit.start true).square
  have hz := transfer_zero hs (spec_factor hn) he
  constructor
  · intro ht
    apply clip_live ht 0 0
    rw [clip,show runBase true = projector from rfl,map_mul,hz]
    rfl
  · intro ht
    apply clip_live ht 0 0
    rw [clip_append,clip,clip,mul_one,map_mul,spec_base,mul_smul_comm,← he,hz,smul_zero]
    rfl

def returnTests (w : List Bool) (d : Bool) :=
  ∀ l, expand l = w → 0 < slots l → large (width l + 3) l →
    ¬ apart (.grow true 1 :: l) ∧ ¬ apart (l ++ [.grow d 1])

theorem tests_of_return {w : List Bool} (h : Carries w d) : returnTests w d := by
  rintro l rfl hn hl
  exact collides h hn hl

theorem faithful_iff_lines :
    Faithful ↔ ∀ q, 8 ≤ q → ∀ w ∈ Nine.lines q, returnTests w true →
      link w ≠ OpenSlot.predictedLink w := by
  rw [Nine.faithful_iff_lines]
  exact ⟨fun h q hq w hw _ => h q hq w hw,fun h q hq w hw he =>
    h q hq w hw (tests_of_return ((OpenSlot.carries_iff_predicted w).mpr he)) he⟩

end
end Burau4.Compass.Cusp
