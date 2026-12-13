import Proofs.CompassIncidence

/-! The three parity scans run in parallel. Two coordinates track
the availability of the last letter for a disjoint unlike pair. -/
namespace Burau4.Compass
open ReflectionWords
noncomputable section

abbrev Bits := Color → Bool

def pushBit (b : Bits) (d : Bool) (i : Color) : Bool :=
  let j := next i (!d)
  update (b j) j

def carry (b : Bits) (w : List Bool) := w.foldl pushBit b

def cyclicBits (w : List Bool) : Bits := fun i => lastBit false (route i w)

theorem carry_spec (b : Bits) (w : List Bool) (i : Color) :
    carry b w (finish i w) = lastBit (b i) (route i w) := by
  induction w generalizing i b with
  | nil => rfl
  | cons d w ih =>
    rw [route,lastBit,finish]
    change carry (pushBit b d) w _ = _
    rw [ih]
    rcases i with _|(_|_) <;> cases d <;> rfl

theorem Square.fixedBits {w : List Bool} (h : Square w) (ho : w.length % 2 = 1) :
    carry (cyclicBits w) w = cyclicBits w := by
  funext i
  have he := carry_spec (cyclicBits w) w i
  rw [(closed_iff _ _).mp h.closed] at he
  exact he.trans (lastBit_reset (h.gap_count i ho).1 _ false)

def takePair (b : Bits) (d : Bool) : Bool :=
  if d then b (some false) else b none

def matching : Bits → List Bool → ℕ
  | _, [] => 0
  | b, d::w => (takePair b d).toNat + matching (pushBit b d) w

def matched (w : List Bool) := matching (cyclicBits w) w

theorem matching_count (b : Bits) (w : List Bool) :
    matching b w + lost (b none) none w + lost (b (some true)) (some true) w +
      lost (b (some false)) (some false) w + (carry b w (some false)).toNat =
    w.count false + (b (some false)).toNat := by
  induction w generalizing b with
  | nil => simp [matching,lost,carry]
  | cons d w ih =>
    have he := ih (pushBit b d)
    rw [matching,lost,lost,lost,show carry b (d::w) = carry (pushBit b d) w from rfl]
    cases d <;> simp [takePair,doubleQ,pushBit,next,update] at he ⊢
    · cases h : b none <;> simp [h] at he ⊢ <;> omega
    · omega

theorem Square.matching_eq {w : List Bool} (h : Square w) (ho : w.length % 2 = 1) :
    matched w + totalLoss w = w.count false := by
  have he := matching_count (cyclicBits w) w
  rw [h.fixedBits ho] at he
  unfold matched totalLoss losses cyclicBits at *
  omega

theorem Square.eight_pairs {w : List Bool} (h : Square w) (ho : w.length % 2 = 1) :
    8 ≤ matched w := by
  have := h.matching_eq ho
  have := h.eight ho
  omega

end
end Burau4.Compass
